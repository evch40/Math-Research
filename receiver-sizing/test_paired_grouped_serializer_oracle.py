"""Independent exhaustive fractional tests for paired_grouped_serializer_oracle."""
from fractions import Fraction as F
import random
import unittest
from paired_grouped_serializer_oracle import PairedTrace,Datagram,GroupID


def groups(m):
    return [None]+[GroupID(r,k) for r in (0,1) for k in range(len(m.routes[r]))]


def brute_rate(model,B,deadlines=None):
    """Independent oracle: enumerate individual packets omitted and all constraints."""
    req=F(0)
    for g in groups(model):
        arrival=model.arrivals(g); event=sorted(zip(arrival,model.w))
        for j in range(model.n):
            amount=0; t=None
            for u,w in event:
                amount+=w
                if amount>B+sum(model.w[:j]):
                    t=u;break
            if deadlines is not None:
                t=deadlines[j] if t is None else min(t,deadlines[j])
            if t is not None:
                for k in range(j+1):
                    if t<=arrival[k]:
                        return None
                    req=max(req,F(sum(model.v[k:j+1]),t-arrival[k]))
    return req


class Tests(unittest.TestCase):
    def test_ties_and_size(self):
        m=PairedTrace([1,2,3],[(0,1,0),(1,3,3)],[(0,2,2),(2,3,3)])
        for R in (F(1),F(2),F(7,3),F(10),F(100)):
            q=m.peak(R)
            self.assertEqual(q["resident"],max(m.replay(R,p)["resident"] for p in groups(m)))
            self.assertEqual(q["resident"],m.replay(R,q["omitted"])["resident"])
        for B in range(8):
            self.assertEqual(m.min_rate(B)["rate"],brute_rate(m,B))

    def test_nonpositive_rate_and_missing(self):
        with self.assertRaises(ValueError):PairedTrace([1],[(0,1,0)],[])
        m=PairedTrace([1],[(0,1,-1)],[(0,1,0)])
        self.assertEqual(m.min_rate(0)["status"],"no_finite_rate")
        self.assertEqual(m.min_rate(1)["status"],"zero_infimum")
        with self.assertRaises(ValueError):m.peak(0)

    def test_random_masks(self):
        rnd=random.Random(111337)
        span_count=0
        cases=750
        for _ in range(cases):
            n=rnd.randrange(1,16)
            def part():
                out=[];i=0
                while i<n:
                    j=min(n,i+rnd.randrange(1,5))
                    out.append((i,j,rnd.randrange(-12,36)));i=j
                return out
            a,b=part(),part()
            if [x[:2] for x in a]!=[x[:2] for x in b]:span_count+=1
            m=PairedTrace([rnd.randrange(1,14) for j in range(n)],a,b,
                          [rnd.randrange(1,20) for j in range(n)])
            R=F(rnd.randrange(1,30),rnd.randrange(1,10))
            q=m.peak(R)
            self.assertEqual(q["resident"],max(m.replay(R,g)["resident"] for g in groups(m)))
            self.assertEqual(q["resident"],m.replay(R,q["omitted"])["resident"])
            z=m.max_postarrival_latency(R)
            brute=max(max(c-a for c,a in zip(replay["completed"],replay["arrivals"]))
                for replay in (m.replay(R,g) for g in groups(m)))
            self.assertEqual(z["latency"],brute)
            wr=m.replay(R,z["omitted"]);i=z["record"]
            self.assertEqual(wr["completed"][i]-wr["arrivals"][i],z["latency"])
            B=rnd.randrange(0,sum(m.w)+2)
            deadlines=[rnd.randrange(-20,80) for i in range(n)] if rnd.randrange(2) else None
            optimum=m.min_rate(B,deadlines)
            expect=brute_rate(m,B,deadlines)
            self.assertEqual(optimum["rate"],expect)
            if expect is not None and expect>0:
                p=optimum["witness"]["omitted"]
                j=optimum["witness"]["first_uncompleted"]
                rr=m.replay(expect,p)
                self.assertEqual(rr["completed"][j],optimum["witness"]["latest_completion"])
                self.assertLessEqual(m.peak(expect)["resident"],B)
                if deadlines is not None:
                    for g in groups(m):
                        self.assertTrue(all(a<=b for a,b in zip(m.replay(expect,g)["completed"],deadlines)))
                smaller=expect*F(999,1000)
                rr_small=m.replay(smaller,p)
                self.assertTrue(rr_small["resident"]>B or (deadlines and
                         any(t>d for t,d in zip(rr_small["completed"],deadlines))))
        print(f"{cases} brute masks/rate cases; differing group partitions in {span_count}.")

if __name__=="__main__":
    unittest.main(verbosity=2)
