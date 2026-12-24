"""Rational-arithmetic finite-data bounds from the separately archived interval certificate."""
from fractions import Fraction as F
import csv, pathlib, sys
def calc(path):
    row=next(csv.DictReader(open(path))); rate=24; Q=int(row['qmax'])
    S=10**9; eps=F(int(row['uncovered_mass_upper_1e9']),S)
    C=F(int(row['leak_scaled_upper_1e9']),S)
    I=F(int(row['ideal_scaled_lower_1e9']),S)
    risk=C+4*rate**3*eps
    assert risk<I
    return (2*Q,Q,rate,float(risk),float(100*(1-risk/I)))
if __name__=='__main__':
    print('prefix_samples,max_reconstructed_period,rate,upper_scaled_risk,lower_percent_vs_steady_ideal')
    print(*calc(sys.argv[1]),sep=',')
