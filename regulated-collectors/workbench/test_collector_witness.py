"""Synthetic witness tests; run: python -m unittest test_collector_witness.py."""
from dataclasses import replace
import math
import random
import unittest

from collector_witness import WitnessEngine
from radial_inverter_envelope import (
    Case,Edge,exact,independent,network,small_fixtures,source_case,
)


class WitnessTests(unittest.TestCase):
    def check_case(self,case,independent_check=False):
        net=network(case)
        witness=WitnessEngine(case,net)
        bounds,meta=exact(case)
        count=0
        for i, row in enumerate(bounds):
            if not row:
                continue
            for obj in ("q_min","q_max","s_max","filter_v"):
                w=witness.local(i,obj)
                self.assertTrue(w["verified"])
                self.assertAlmostEqual(w["value"],row[obj],places=9)
                if independent_check:
                    q,s,_,res,_=independent(case,w["p_inputs_pu"])
                    self.assertLess(res,2e-9)
                    if obj.startswith("q_"):
                        direct=q[i]
                    elif obj=="s_max":
                        direct=s[i]
                    else:
                        v=case.voltage[i]
                        p=w["p_inputs_pu"][i]+(case.p_add[i] if case.p_add else 0.)
                        direct=abs(v+complex(.005,.12)*complex(p,-q[i])/v)
                    self.assertAlmostEqual(w["value"],direct,places=8)
                count+=1
        for obj in ("q_min","q_max"):
            w=witness.local(0,obj)
            self.assertAlmostEqual(w["value"],meta["root_"+obj],places=9)
            count+=1
        for i in range(1,len(case.parent)):
            for j,end in enumerate(("child","parent")):
                current=witness.terminal(i,end,"current")
                apparent=witness.terminal(i,end,"apparent")
                self.assertAlmostEqual(current["value"],meta["current_pu"][i][j],places=9)
                self.assertTrue(apparent["verified"])
                if independent_check:
                    q,s,I,res,vm=independent(case,apparent["p_inputs_pu"])
                    V=case.voltage[case.parent[i]] if j else (
                        vm[list(case.pq).index(i)] if i in case.pq else case.voltage[i])
                    self.assertAlmostEqual(apparent["value"],V*I[i-1][j],places=8)
                count+=2
        return count

    def test_published_fixtures(self):
        for case,_ in small_fixtures():
            with self.subTest(case=case.name):
                self.assertGreaterEqual(self.check_case(case,True),10)

    def test_interior_optimizer_families(self):
        cs={case.name:case for case,_ in small_fixtures()}
        w=WitnessEngine(cs["strict_interior_q_min"]).local(1,"q_min")
        self.assertEqual(w["reconstruction_family"],"minimum")
        self.assertAlmostEqual(w["p_inputs_pu"][2],-.15,places=12)
        w=WitnessEngine(cs["strict_interior_s_max"]).local(1,"s_max")
        self.assertAlmostEqual(w["value"],2.,places=12)
        self.assertAlmostEqual(w["p_inputs_pu"][1],0.,places=12)
        w=WitnessEngine(cs["interior_shifted_filter_max"]).local(1,"filter_v")
        self.assertLess(abs(w["p_inputs_pu"][1]),.69)
        e0=Edge(0.,1.,phase_limit=.9)
        cs=Case("shifted_disk",(-1,0),(1.,1.),(0.,-.5),(0.,.5),(None,e0))
        w=WitnessEngine(cs).local(1,"s_max",disk_center=(0.,2.))
        self.assertAlmostEqual(w["value"],2.,places=12)
        self.assertAlmostEqual(w["p_inputs_pu"][1],0.,places=12)

    def test_terminal_strict_interior(self):
        # Deliberately large synthetic charging moves the maximum into the angle interval.
        e=Edge(0.,1.,3.,phase_limit=.9)
        cs=Case("terminal_interior",(-1,0),(1.,1.),(0.,-.4),(0.,.4),(None,e))
        w=WitnessEngine(cs)
        for end in ("child","parent"):
            for obj in ("apparent","current"):
                out=w.terminal(1,end,obj)
                self.assertAlmostEqual(out["angle_rad"],0.,places=12)
                self.assertAlmostEqual(out["p_inputs_pu"][1],0.,places=12)
                self.assertAlmostEqual(out["value"],1.5,places=12)

    def test_tied_secants_and_singleton(self):
        parent=Edge(.1,.3)
        child=Edge(.1,.3)
        cs=Case("equal_secant_singleton",(-1,0,1,1,1),(1.,)*5,
                (0.,.07,0.,0.,.02),(0.,.07,.2,.2,.02),
                (None,parent,child,child,child))
        self.check_case(cs,True)
        w=WitnessEngine(cs).local(1,"q_max")
        self.assertEqual(w["p_inputs_pu"][4],.02)
        self.assertEqual(w["p_inputs_pu"],WitnessEngine(cs).local(1,"q_max")["p_inputs_pu"])

    def test_actual_benchmark_layout(self):
        for size in (True,False):
            cs,_=source_case(size,1.)
            self.assertGreaterEqual(self.check_case(cs,True),50)

    def test_seeded_tree_cases(self):
        rnd=random.Random(701144)
        count=0
        for k in range(64):
            n=rnd.randrange(3,11)
            parent=(-1,*(rnd.randrange(i) for i in range(1,n)))
            V=(1.,*(rnd.uniform(.995,1.005) for _ in range(n-1)))
            lo=(0.,*(rnd.uniform(-.075,.025) for _ in range(n-1)))
            hi=tuple(x+(rnd.uniform(.025,.1) if i and i%6 else 0.) for i,x in enumerate(lo))
            q=(0.,*(rnd.uniform(-.2,.2) for _ in range(n-1)))
            p_add=(0.,*(rnd.uniform(-.045,.045) for _ in range(n-1)))
            edges=(None,*(Edge(rnd.uniform(.02,.1),rnd.uniform(.2,.35),
                  rnd.uniform(0.,.008),phase_limit=.85) for _ in range(n-1)))
            cs=Case(f"tree_{k}",parent,V,lo,hi,edges,q,p_add)
            count+=self.check_case(cs)
        print(f"Replayed {count} random-tree extrema.")
        self.assertGreater(count,2000)

    def test_depth_without_recursion(self):
        n=1200
        cs=Case("deep_chain",(-1,*range(n-1)),(1.,)*n,
            (0.,)*n,(0.,)+(.00001,)*(n-1),
            (None,)+(Edge(.1,.2),)*(n-1))
        w=WitnessEngine(cs).terminal(1,"child","current")
        self.assertTrue(w["verified"])
        self.assertGreater(w["p_inputs_pu"][-1],9.99e-6)

    def test_bad_scenario_fails_not_fabricated(self):
        cs,_=small_fixtures()[0]
        w=WitnessEngine(cs)
        with self.assertRaises(ValueError):
            w.replay([0.,.10,10.,0.])
        with self.assertRaises(ValueError):
            w.local(0,"filter_v")
        with self.assertRaises(ValueError):
            w.terminal(1,end="ambiguous")

if __name__=="__main__":
    unittest.main(verbosity=2)
