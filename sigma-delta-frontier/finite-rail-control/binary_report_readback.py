"""Independent bit-loop, Fourier-integral and count audit of selected finite input-rail records."""
import numpy as np,csv,hashlib,math
from pathlib import Path
from fractions import Fraction
from scipy.special import expit
from collections import defaultdict
here=Path(__file__).resolve().parent
base=here.parent/'sigma_compute'/'two-rail'
def raw(path):
    with (base/path).open() as f:return list(csv.DictReader(f))
r=raw('evidence/two_rail_records.csv')
select=[('32','half_dc','binary_rotor',6),('100','multitone','binary_held',23),('320','half_dc','binary_rotor',71),('640','biased_tone','binary_fixed_half',99)]
out=[]
for rate,pay,pol,k in select:
    a=next(o for o in r if (o['rate'],o['payload'],o['policy'],o['rep'],o['bad_rail'],o['b'])==(rate,pay,pol,str(k),'0','8'))
    l,H,q,p,Q,n,rst,cur,inc,core,g=[int(a[col]) for col in ['rate','H','rail_q','rail_p','Q','n_samples','reset_code','rotor_phase','slope_code','core','guard']];val=rst*Q//q; e=Q*p//(2*q); bit=np.empty(n,np.int8); z=np.empty(n)
    for it in range(n):
        if pol=='binary_held': delta=e if 2*inc>=H else -e
        else:cur+=inc;delta=e if cur>=H else -e;cur%=H
        angle=2*math.pi*((it+1)%(8*l))/(8*l)
        if pay=='half_dc': v=int(Q*(Fraction(1,2)+Fraction(5,32*l)))
        elif pay=='multitone':v=round(Q*(.5+math.sqrt(2)*math.cos(angle)/16+math.cos(2*angle)/25))
        else:v=round(Q*(.5+math.sqrt(2)*(1-math.cos(angle))/16))
        val+=v+delta;bit[it]=val>=Q;val-=int(bit[it])*Q;z[it]=2*((v+delta)/Q-bit[it])
    bsha=hashlib.sha256(np.packbits(bit,bitorder='little').tobytes()).hexdigest()
    T=core+2*g; ks=np.arange(-math.ceil(T*.75),math.ceil(T*.75)+1); f=abs(ks/T); gain=np.float64(f<=.5);mask=(f>.5)&(f<.75);v=(f[mask]-.5)*4;gain[mask]=expit(1/v-1/(1-v)); coeff=np.fft.fft(z)[ks%n]/n*gain
    delta=ks[:,None]-ks;w=(-1.)**delta*np.sinc(delta*core/T);y=(np.conj(coeff)@(w@coeff)).real;ref=float(a['mse_core_continuous'])
    out.append([l,pay,pol,k,str(bsha==a['bit_sha']),y,ref,abs(y/ref-1)])
groups=defaultdict(list)
for x in r:
    if x['rate']=='320' and x['b']=='8' and x['bad_rail']=='0' and x['payload'] in ('half_dc','multitone'):
        groups[x['payload'],x['policy']].append(float(x['mse_core_continuous']))
with (here/'binary-readback.csv').open('w',newline='') as f:
    w=csv.writer(f);w.writerow(['rate','payload','rule','startup','exact_bits_match','direct_pair_integral','reported_core_integral','relative_error']);w.writerows(out)
for group,ls in groups.items():print(group,len(ls),np.mean(ls),np.std(ls,ddof=1)/np.sqrt(len(ls)))
print(out)
