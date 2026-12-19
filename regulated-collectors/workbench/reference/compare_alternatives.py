"""Validate the three bundled synthetic alternatives, including selection of changed links."""
import json
from pathlib import Path
from ampacity_check import certify
BASE=Path(__file__).resolve().parent
def load(n): return json.loads((BASE/n).read_text(encoding="utf-8"))
def check(test, text):
    if not test: raise ValueError(text)
if __name__=="__main__":
    original,cap,revised=[load(n) for n in ("original10.json","cap9p4.json","upgrade10.json")]
    ids=[b['id'] for b in original['buses']]
    check(all([b['id'] for b in s['buses']]==ids for s in (cap,revised)),"changed bus identities/order")
    check(cap['lines']==original['lines'],"cap unexpectedly changed conductors")
    for s,high in [(original,10),(cap,9.4),(revised,10)]:
        check(all(b['active_mw']==[0,high] for b in s['buses'][1:]),"unexpected dispatch boxes")
    o={(l['parent'],l['child']):l for l in original['lines']}
    u={(l['parent'],l['child']):l for l in revised['lines']}
    check(set(o)==set(u),"different reference topology")
    changes={edge for edge in o if o[edge]!=u[edge]}
    overloads={l['child'] for l in certify(original)['over_limit']}
    check(len(changes)==10 and {c for _,c in changes}==overloads,"change set not equal to original overlimit set")
    check(all(o[e]['rating_a']==300 and u[e]['rating_a']==480 for e in changes),"unexpected rating class")
    for p,c in sorted(changes): print(f'{p} -> {c}: 300 to 480 A (modeled class)')
    for case in (cap,revised):
        count=sum(b['voltage_pu']!=a['voltage_pu'] for a,b in zip(original['buses'],case['buses']))
        print(f'{count} static target values changed from the original.')
