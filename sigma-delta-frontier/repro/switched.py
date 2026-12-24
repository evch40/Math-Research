#!/usr/bin/env python3
"""Uncalibrated switched sample/hold behavioral reference using the ngspice shared library."""
import ctypes as C
from ctypes.util import find_library
import csv, math, json, argparse
from pathlib import Path
import numpy as np
def netlist(seq,offset,ron,rleak,vth):
    # Assume a 1 MHz sample clock; switches capture next state and signed bit
    # in A, copy state to feedback in nonoverlapping B. Input held externally.
    ns=len(seq)
    lines=['Static DC and two-phase sample/hold first-order behavioral modulator',
       'VA a 0 pulse(0 1 0.10u 0.5n 0.5n 0.20u 1u)',
       'VB b 0 pulse(0 1 0.55u 0.5n 0.5n 0.20u 1u)',
       f'.model sm sw(ron={ron:g} roff=1e13 vt=0.5 vh=0.05)',
       f'Vd d 0 {offset:.15g}', f'Vth th 0 {vth:.15g}',
       'Badd ainput 0 v=v(st)+v(in)+v(d)',
       'Bq qsrc 0 v=(v(ainput) >= v(th) ? 1 : -1)',
       'Bnext nsrc 0 v=v(ainput)-v(qsrc)',
       'S1 nsrc hold a 0 sm','S2 qsrc qhold a 0 sm',
       'Bbuf buf 0 v=v(hold)','S3 buf st b 0 sm',
       'Ch hold 0 5p ic=-0.1875','Cs st 0 5p ic=-0.1875','Cq qhold 0 5p ic=-1',
       f'Rh hold 0 {rleak:.8g}',f'Rs st 0 {rleak:.8g}',f'Rq qhold 0 {rleak:.8g}',
       f'Vin in 0 pwl(0 {seq[0]:.16g}']
    for i,u in enumerate(seq[1:],1):lines.append(f'+ {i-0.02:.5f}u {seq[i-1]:.16g} {i:.5f}u {u:.16g}')
    lines+=['+ )','.options method=gear reltol=1e-6 abstol=1e-12',
            f'.tran 5n {ns}u 0 5n uic','.save v(st) v(qhold) time','.end']
    return lines
class Vec(C.Structure):
    _fields_=[('name',C.c_char_p),('kind',C.c_int),('flags',C.c_short),('real',C.POINTER(C.c_double)),('complex',C.c_void_p),('n',C.c_int)]
CB=C.CFUNCTYPE(C.c_int,C.c_char_p,C.c_int,C.c_void_p)
def main(out):
    lib=C.CDLL(find_library('ngspice') or 'libngspice.so.0');logs=[]
    @CB
    def send(s,i,x):
        logs.append(s.decode('utf8','replace'));return 0
    lib.ngSpice_Init(send,None,None,None,None,None,None)
    lib.ngGet_Vec_Info.argtypes=[C.c_char_p];lib.ngGet_Vec_Info.restype=C.POINTER(Vec)
    def vec(n):
        v=lib.ngGet_Vec_Info(n.encode())
        if not v:raise RuntimeError('\n'.join(logs[-40:]))
        v=v.contents;return np.ctypeslib.as_array(v.real,shape=(v.n,)).copy()
    out=Path(out);N=128;seq=math.sqrt(2)*(1-np.cos(2*np.pi*np.arange(1,N*3+1)/N))/8;rows=[]
    for tag,r,l,th,d in [('idealish',25,1e15,0,0),('offset',25,1e15,0,math.sqrt(2)/64),
                        ('leak',25,1e8,0,math.sqrt(2)/64),('settle',16000,1e15,0,math.sqrt(2)/64),
                        ('threshold',25,1e15,.03,math.sqrt(2)/64)]:
        lines=netlist(seq,d,r,l,th);tar=(out/'switched_example.cir')
        if tag=='offset':tar.write_text('\n'.join(lines)+'\n')
        arr=(C.c_char_p*(len(lines)+1))(*[q.encode() for q in lines],None)
        assert lib.ngSpice_Circ(arr)==0
        assert lib.ngSpice_Command(b'run')==0
        t=vec('time');state=vec('v(st)');bit=vec('v(qhold)')
        if t[-1]<(len(seq)-.05)*1e-6: raise RuntimeError('\n'.join(logs[-40:]))
        sample=(np.arange(len(seq))+.88)*1e-6
        u0=-.1875
        for i,(xx,st,bb) in enumerate(zip(seq,np.interp(sample,t,state),np.interp(sample,t,bit))):
            pre=u0+xx+d; qb=1 if pre>=th else -1;u0=pre-qb
            rows.append(dict(model=tag,n=i+1,input=xx,offset_signed=d,ron_ohm=r,rleak_ohm=l,
                         comparator_v=th,state=st,analog_bit_level=bb,bit_sign=1 if bb>=0 else -1,
                         ideal_bit=qb,ideal_state=u0))
        lib.ngSpice_Command(b'destroy all')
    with open(out/'switched.csv','w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    print('rows',len(rows),'; simulator:',[s for s in logs if 'ngspice-' in s.lower()][:3])
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--out',default='results');main(p.parse_args().out)
