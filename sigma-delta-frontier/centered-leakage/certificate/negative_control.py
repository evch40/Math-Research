"""Exact rational, individual-input counterexample in the finite population-improvement case."""
from fractions import Fraction as F
from pathlib import Path
import csv
a=F(47,48);ell=1-a;x=F(1,29);q=30;delta=x+ell/2
lo=ell/(1-a**q);hi=ell+ell*a**(q-1)/(1-a**q)
assert lo<delta<hi
word=[0]*(q-1)+[1];v0=delta/ell-1/(1-a**q);v=v0;actual=[]
for _ in range(q):
 t=a*v+delta;bit=t.numerator//t.denominator;v=t-bit;actual.append(bit)
assert actual==word and v==v0
mse=4*(x-F(1,q))**2;assert mse==F(1,189225) and min(F(24,29),F(24,30))>F(3,4)
with Path('negative-control.csv').open('w',newline='') as f:
 w=csv.writer(f);w.writerow(['rate','nominal_x','leaky_a','leaky_frequency','rational_plate_left','rational_plate_right','drive','confirmed_cycle','ideal_MSE','leaky_MSE']);w.writerow([24,x,a,F(1,q),lo,hi,delta,''.join(map(str,actual)),'0',mse])
