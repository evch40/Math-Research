"""Two integer transcripts with identical nine-sum records.
Use Python 3.10+, assertions enabled. Needs the companion Collisions.py.
"""
from fractions import Fraction as Fr
from pathlib import Path
import json

import Collisions as C
import Nine


def check():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    image = Nine.layout()
    data = json.loads(Path(__file__).with_name("NineAmbiguity.json").read_text())
    board = data["board"]
    assert C.wall==Nine.wall and C.V==10**16 and C.K==62
    assert board["gain"]==99*C.S//100 and board["bond"]==480
    for key in ("x","y"):
        v,e = C.field(board,key)
        scale = C.V//10**8
        y = data[key]
        C.ints(y,124)
        assert max(map(abs,y)) < 2**31
        cost = (max(abs(scale*a-b) for a,b in zip(y,v))+e)/scale
        assert isinstance(cost,Fr) and cost < Fr(355,2)
        assert Nine.summarize(image,y)==Nine.summarize(image,[-a for a in reversed(y)])
        print(key,"integer-report error bound (nV):",float(cost))
    print("PASS: collision at 177.5 nV; horizontal bonds 480 and 511")


if __name__=="__main__":
    check()

