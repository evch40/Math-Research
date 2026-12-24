#!/usr/bin/env python3
"""Exact exhaustive pulse-count check across design points."""
import argparse,math
from pathlib import Path
import numpy as np
from benchmark import rows_csv
def sweeps():
 for W in range(2,14):
  J=1<<W
  for K in sorted({2,3,5,8,16,33,J//2+1,J}):
   if K>J:continue
   B=(J-1+K-2)//(K-1);ids=np.arange(J);rem=ids.copy();prev=None
   changes=np.zeros(J,int)
   for b in range(B):
    take=np.minimum(rem,K-1);rem-=take
    assert np.all((take>=0)&(take<K))
    if prev is not None:changes+=take!=prev
    prev=take
   assert np.all(rem==0) and (B-1)*(K-1)<J-1 and np.max(changes)<=2
   yield dict(W=W,J=J,K=K,B=B,width=(K-1)/J,max_transitions=max(changes),distinct_sums=len(np.unique(ids-rem)))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--out',default='results');rows_csv(Path(p.parse_args().out)/'precharge.csv',sweeps())
