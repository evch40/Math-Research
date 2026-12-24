#!/usr/bin/env python3
"""Small deterministic smoke tests independent of long benchmark runs."""
from fractions import Fraction
import numpy as np
from benchmark import state_record,Q,response,table
from static_dc import rational_lines
def main():
    count=0;codes=16
    # All one-step payload/states on 4-bit grid; includes exact threshold ties.
    for x in range(codes):
     for z in range(codes):
        q,margin=state_record([x*(Q//codes)],1,z*(Q//codes))
        assert int(q[0])==(1 if z+x>=codes else -1)
        count+=1
    # Constant rational (possibly very small denominator); full direct orbit FFT vs
    # closed DC formula. The latter indexes frequencies by modular inverse.
    for den in (17,31,57,131):
      for p in range(1,den):
        c=Fraction(p,den);q=c.denominator
        for L in (5,12,27):
            z=Fraction(7,23);bits=[]
            for _ in range(q):
                z+=c; v=int(z>=1);z-=v;bits.append(2*v-1)
            e=float(2*c-1)-np.array(bits)
            f=np.fft.rfftfreq(len(e))*L
            # nonzero input period here, Nyquist and DC zero weight or zero bin
            actual=2*np.sum(abs(np.fft.rfft(e)/q*response(f))**2)
            assert abs(actual-rational_lines(L,c))<2e-14
            count+=1
    a=table(216,'biased')
    u,v=state_record(a,8,7*Q//19)
    assert 2*v>len(u)
    assert np.all(response(np.array([0,.125,.5,.75]))==[1,1,1,0])
    print(count,'small-grid and full-orbit comparisons passed; interval trajectory passed')
if __name__=='__main__':main()
