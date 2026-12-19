"""Independent black-box acceptance for radial collector CLI (offline).
Invoke: python test_acceptance.py path/to/collector_cli.py
Contains only invented networks and independent analytic expected values.
"""
import copy
import json
import math
from pathlib import Path
import os
import subprocess
import sys
import tempfile
import unittest


def fixture():
    return {"schema_version": 1, "name": "Acceptance toy: balanced lossless one line",
            "base": {"voltage_kv_ll": 20, "apparent_mva_3ph": 100, "frequency_hz": 60},
            "buses": [{"id": "slack", "voltage_pu": 1},
                      {"id": "machine", "voltage_pu": 1, "active_mw": [0,60]}],
            "lines": [{"parent": "slack", "child": "machine", "r_ohm": 0,
                       "x_ohm": .4, "charging_uf": 0, "angle_limit_deg": 25}]}


def charged_fixture():
    obj=fixture()
    obj["buses"][0]["voltage_pu"]=1.02
    obj["buses"][1].update(voltage_pu=.99, active_mw=[0,0])
    obj["lines"][0]["charging_uf"]=.4/(2*math.pi*60*4)*1e6
    return obj


class Acceptance(unittest.TestCase):
    def cli(self,obj,code,*,mode="json",raw=False):
        with tempfile.TemporaryDirectory() as root:
            path=Path(root)/"case.json"
            path.write_text(obj if raw else json.dumps(obj),encoding="utf-8")
            result=subprocess.run([sys.executable,str(ENTRY),str(path),"--format",mode],
                                  cwd=root,capture_output=True,text=True,timeout=25,
                                  env={**os.environ,"OPENBLAS_NUM_THREADS":"1","PYTHONDONTWRITEBYTECODE":"1"})
            self.assertEqual(result.returncode,code,(obj,result.stdout,result.stderr))
            self.assertNotIn("Traceback",result.stderr)
            if code==2:
                self.assertTrue(result.stderr.strip(),obj)
                self.assertFalse(result.stdout.strip(),obj)
                return result.stderr
            if mode=="json":
                return json.loads(result.stdout,parse_constant=lambda x:self.fail("Non-finite emitted: "+x))
            return result.stdout

    def test_no_optional_limits_is_not_qualified_pass(self):
        self.cli(fixture(),0)
        t=self.cli(fixture(),0,mode="markdown")
        self.assertRegex(t.lower(),r"(not supplied|unrated|not checked|no[_ ].*limits)")

    def test_signed_reactive_mva_and_internal_voltage_failures(self):
        a=fixture()
        a["buses"][1].update(mva_limit=60.03,reactive_mvar_limits=[-.001,1.81],
                             filter={"r_ohm":.1,"x_ohm":.32,"e_limit_pu":1.018})
        a["lines"][0]["rating_a"]=1733
        self.cli(a,0)
        for k,v in [("mva_limit",60),("reactive_mvar_limits",[-.001,1.795]),
                    ("filter",{"r_ohm":.1,"x_ohm":.32,"e_limit_pu":1.017})]:
            q=copy.deepcopy(a)
            q["buses"][1][k]=v
            self.cli(q,1)
        a["lines"][0]["rating_a"]=1732
        self.cli(a,1)

    def test_physical_feasibility_is_not_rated_breach(self):
        a=fixture()
        a["lines"][0]["angle_limit_deg"]=2
        self.cli(a,2)
        a["lines"][0]["angle_limit_deg"]=100
        self.cli(a,2)
        a["lines"][0]["angle_limit_deg"]=25
        a["lines"][0]["r_ohm"]=.8
        self.cli(a,0)  # bilateral limit atan(x/r)=26.565 deg > 25
        a["lines"][0]["angle_limit_deg"]=30
        r=self.cli(a,0) # actual supported chart correctly narrows to bilateral branch
        self.assertAlmostEqual(r["lines"][0]["strict_angle_branch_abs_limit_deg"],26.565051177,places=7)

    def test_charging_one_end_and_absorbing_reactive(self):
        a=charged_fixture()
        a["lines"][0]["rating_a"]=1438
        a["buses"][1]["reactive_mvar_limits"]=[-49.31,0]
        self.cli(a,0)
        a["lines"][0]["rating_a"]=800
        self.cli(a,1)  # child 1437.60 A, parent 277.13 A, p_i=0
        a["lines"][0]["rating_a"]=1438
        a["buses"][1]["reactive_mvar_limits"]=[-49.29,0]
        self.cli(a,1)

    def test_two_sided_power_sign_and_numerical_boundary(self):
        a=fixture()
        a["buses"][1]["active_mw"]=[-60,0]
        a["buses"][1]["mva_limit"]=60.03
        self.cli(a,0)
        a["buses"][1]["mva_limit"]=60.02704261543423
        self.cli(a,3)

    def test_internal_voltage_uses_signed_absorbing_vars(self):
        a=charged_fixture()
        a["buses"][1]["filter"]={"r_ohm":0,"x_ohm":.16,"e_limit_pu":.98}
        self.cli(a,0)  # actual E=.97008 pu despite V=.99 pu
        a["buses"][1]["filter"]["e_limit_pu"]=.97
        self.cli(a,1)

    def physical_line(self,parent,child,g,b,angle):
        zbase=4
        return {"parent":parent,"child":child,"r_ohm":zbase*g/(g*g+b*b),
                "x_ohm":zbase*b/(g*g+b*b),"charging_uf":0,"angle_limit_deg":angle}

    def test_interior_active_power_worst_is_not_a_box_corner(self):
        a=fixture()
        a["buses"]=[{"id":"slack","voltage_pu":1},
                    {"id":"machine","voltage_pu":1,"active_mw":[2.5,9.5],
                     "mva_limit":120.066},
                    {"id":"end","voltage_pu":1.05,"active_mw":[2.09,2.11]}]
        a["lines"]=[self.physical_line("slack","machine",.03,1,8),
                    self.physical_line("machine","end",.4,24,8)]
        self.cli(a,1) # corners <= 120.06071 but interior requires 120.07064
        a["buses"][1]["mva_limit"]=120.071
        self.cli(a,0)

    def test_incompatible_independent_mva_maxima_do_not_false_fail(self):
        a=fixture()
        a["buses"][1].update(active_mw=[0,100],mva_limit=100.3)
        a["lines"]=[self.physical_line("slack","machine",.5,1,55)]
        self.cli(a,0) # exact Smax=100; combining max P and max |Q| would give 100.694...
        a["buses"][1]["reactive_mvar_limits"]=[-10,10]
        self.cli(a,1) # true absorption about 11.8034 MVAr, while Q at the P-box endpoints is 0

    def test_numeric_provenance_golden_report_and_base_invariance(self):
        a=fixture()
        a["buses"][1]["filter"]={"r_ohm":.1,"x_ohm":.32}
        expected={"q":1.8016229225775726,"s":60.027042615434226,"i":1732.8314606339045,"e":1.0175528865284327}
        for base in [100,200]:
            a["base"]["apparent_mva_3ph"]=base
            result=self.cli(a,0)
            self.assertEqual(result["status"],"no_supplied_limits")
            b=result["buses"][1]
            self.assertAlmostEqual(b["reactive_mvar"][1],expected["q"],places=8)
            self.assertAlmostEqual(b["apparent_mva"]["max"],expected["s"],places=8)
            self.assertAlmostEqual(b["converter_terminal_current_a"]["max"],expected["i"],places=7)
            self.assertAlmostEqual(b["filter_voltage_pu"]["max"],expected["e"],places=9)
            self.assertEqual(b["apparent_mva"]["status"],"not_rated")
            for w in result["witnesses"]:
                self.assertTrue(w["replay"]["verified"])
                self.assertLess(abs(w["expected"]["value"]-w["replay"]["value"]),1e-5)
        a=charged_fixture();a["lines"][0]["rating_a"]=800
        result=self.cli(a,1); line=result["lines"][0]
        self.assertAlmostEqual(line["child_terminal"]["max_current_a"],1437.6021702821683,places=7)
        self.assertAlmostEqual(line["parent_terminal"]["max_current_a"],277.1281292110204,places=7)
        self.assertEqual(line["child_terminal"]["status"],"exceeds")
        self.assertEqual(line["parent_terminal"]["status"],"within")
        self.assertAlmostEqual(result["buses"][1]["reactive_mvar"][0],-49.302,places=8)

    def test_invalid_schema_and_topology(self):
        def line(key,val):
            x=fixture()
            x["lines"][0][key]=val
            return x
        def bus(key,val,i=1):
            x=fixture()
            x["buses"][i][key]=val
            return x
        cases=[line("x_ohm",0),line("r_ohm",-.3),line("rating_a",-100),line("charging_uf",-.2),
               line("parent","machine"),line("child","slack"),line("parent","missing"),
               line("x_ohm",True),line("x_ohm",1e-200),line("x_ohm",float("inf")),line("x_ohm",float("nan")),
               bus("active_mw",[1,0]),bus("active_mw",[0,True]),bus("active_mw",[0,"60"]),
               bus("active_mw",[0,1],i=0),bus("voltage_pu",0),bus("voltage_pu",-1),
               bus("mva_limit",-1),bus("mode","PQ"),bus("id","slack"),
               bus("filter",{"r_ohm":.1,"x_ohm":.32,"e_limit_pu":-1}),
               bus("reactive_mvar_limits",[1,-1])]
        for basekey in ["frequency_hz","apparent_mva_3ph","voltage_kv_ll"]:
            a=fixture();a["base"][basekey]=0;cases.append(a)
        a=fixture();a["base"]["phase"]="unbalanced";cases.append(a)
        a=fixture();a["lines"]*=2;cases.append(a)
        a=fixture();a["lines"]=[];cases.append(a)
        a=fixture();a["schema_version"]=2;cases.append(a)
        a=fixture();a["schema_version"]=True;cases.append(a)
        for a in cases:
            with self.subTest(a=a):
                self.cli(a,2)
        self.cli('{"schema_version":1,"schema_version":2}',2,raw=True)
        self.cli('{"schema_version":1,"base":{"voltage_kv_ll":1,"voltage_kv_ll":2}}',2,raw=True)
        self.cli('{"schema_version":1,',2,raw=True)


if __name__=="__main__":
    ENTRY=Path(sys.argv.pop(1)).resolve()
    unittest.main()
