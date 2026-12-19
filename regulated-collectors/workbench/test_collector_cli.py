"""Portable black-box validation for the collector JSON CLI."""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE=Path(__file__).resolve().parent
APP=HERE/"collector_cli.py"
LARGE=HERE/"example_all_630.json"
MIXED=HERE/"example_mixed_630_185.json"
OPT=HERE/"example_mixed_optimized.json"

class TestWorkbench(unittest.TestCase):
    def call(self,p,*extra):
        return subprocess.run([sys.executable,str(APP),str(p),*extra],capture_output=True,text=True)
    def input(self,data,*extra,raw=False):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/"case.json"
            p.write_text(data if raw else json.dumps(data),encoding="utf-8")
            return self.call(p,*extra)
    def case(self):
        return json.loads(LARGE.read_text(encoding="utf-8"))
    def valid(self,p,code=0):
        self.assertEqual(p.returncode,code,p.stderr)
        self.assertFalse(p.stderr)
        return json.loads(p.stdout)
    def invalid(self,p,phrase):
        self.assertEqual(p.returncode,2,p.stderr)
        self.assertFalse(p.stdout)
        self.assertIn(phrase,p.stderr)
    def test_three_examples(self):
        a=self.valid(self.call(LARGE))
        b=self.valid(self.call(MIXED),1)
        c=self.valid(self.call(OPT))
        self.assertAlmostEqual(a["buses"][7]["filter_voltage_pu"]["max"],1.0468746834857205,9)
        self.assertAlmostEqual(a["buses"][7]["rectangle_upper_only"]["filter_voltage_pu_upper"],1.0584301151399234,9)
        self.assertAlmostEqual(b["buses"][1]["apparent_mva"]["max"],35.0213672217773,7)
        self.assertAlmostEqual(c["buses"][1]["apparent_mva"]["max"],19.916553504206636,7)
        self.assertFalse(any("filter_voltage_pu" in x for x in c["buses"]))
        for r in (a,b,c):
            self.assertTrue(r["witnesses"])
            self.assertTrue(all(w["replay"]["verified"] for w in r["witnesses"]))
    def test_targeted_witness(self):
        a=self.valid(self.call(LARGE,"--witness","root:q_min","--witness","T7:filter_max"))
        self.assertEqual([(w["target"],w["objective"]) for w in a["witnesses"]],[("root","q_min"),("T7","filter_max")])
        self.assertTrue(all(w["active_mw_by_bus"]["root"] is None for w in a["witnesses"]))
    def test_supplied_limit_behavior(self):
        c=self.case()
        c["lines"][0]["rating_a"]=611.75
        a=self.valid(self.input(c,"--no-witness"),1)
        self.assertEqual(a["lines"][0]["child_terminal"]["status"],"within")
        self.assertEqual(a["lines"][0]["parent_terminal"]["status"],"exceeds")
        c=self.case()
        c["buses"][1]["mva_limit"]=10.00291890206326
        a=self.valid(self.input(c,"--no-witness"),3)
        self.assertEqual(a["buses"][1]["apparent_mva"]["status"],"numerically_marginal")
        c=self.case()
        c["buses"][7]["filter"]["e_limit_pu"]=1.04
        a=self.valid(self.input(c,"--no-witness"),1)
        self.assertEqual(a["buses"][7]["all_full"]["filter_limit_comparison_only"],"within")
        self.assertEqual(a["buses"][7]["filter_voltage_pu"]["status"],"exceeds")
    def test_invalid(self):
        c=self.case();c["buses"][0]["mva_limit"]=11
        self.invalid(self.input(c),"unsupported field")
        c=self.case();c["lines"][0]["angle_limit_deg"]=.001
        self.invalid(self.input(c),"phase interval")
        c=self.case();c["lines"][0]["charging_uf"]=float("nan")
        self.invalid(self.input(c),"non-finite")
        self.invalid(self.input('{"schema_version":1,"schema_version":1}',raw=True),"duplicate JSON")
    def test_deterministic_and_markdown(self):
        a=self.call(LARGE)
        self.assertEqual(a.stdout,self.call(LARGE).stdout)
        m=self.call(LARGE,"--format","markdown","--no-witness")
        self.assertEqual(m.returncode,0,m.stderr)
        self.assertIn("## Both line terminals",m.stdout)
        self.assertNotIn("## Replayed attaining scenarios",m.stdout)

if __name__=="__main__":
    unittest.main()
