"""Independent brute oracle for tests of offline receiver-sizer.

No import of research implementation. Exact fractions, arbitrary small finite paired
and grouped traces, enumerate the entire allowed erasure family. Admission at full
timestamp, instantaneous joint admission/completion ties.
"""
from fractions import Fraction
from itertools import product
import random
from collections import defaultdict

def expand(groups):
    return [(g['arrival_ns'],ni) for ni,g in enumerate(groups)
            for _ in range(g['first'],g['stop'])]

def rep(x, fed=None, erase=0, R=None):
    R=Fraction(x['serializer_mbit_s'])/8000 if R is None else R
    a,b=[expand(x[key]) for key in ('feed_a','feed_b')]
    arrivals=[]
    for (t,aid),(s,bid) in zip(a,b):
        arrivals.append(s if fed==0 and (erase>>aid)&1 else
                        t if fed==1 and (erase>>bid)&1 else min(t,s))
    c=[]
    events=defaultdict(int)
    for t,h,w in zip(arrivals,x['service_work_bytes'],x['memory_bytes']):
        c.append(max(t,c[-1] if c else t)+Fraction(h)/R)
        events[t]+=w
        events[c[-1]]-=w
    resident=peak=0
    for t,diff in sorted(events.items()):
        resident+=diff
        peak=max(peak,resident)
    assert resident==0
    return peak,arrivals,c

def choices(x):
    yield None,0
    for f,k in enumerate(('feed_a','feed_b')):
        for mask in range(1,1<<len(x[k])):
            yield f,mask

def req(x):
    """Largest positive rational required rate (decimal Mbps), or None if infeasible."""
    P=Fraction(0)
    cap=x.get('ram_budget_bytes')
    d=x.get('completion_deadline_ns')
    if cap is None and d is None:return P
    w=x['memory_bytes']
    h=x['service_work_bytes']
    for f,e in choices(x):
        pk,a,c=rep(x,f,e)
        for j in range(len(w)):
            t=d[j] if d is not None else None
            if cap is not None:
                limit=cap+sum(w[:j])
                b=0
                for k in sorted(range(len(w)),key=lambda z:a[z]):
                    b+=w[k]
                    if b>limit:
                        t=a[k] if t is None else min(t,a[k]);break
            if t is None:continue
            for k in range(j+1):
                if t<=a[k]:return None
                P=max(P,Fraction(8000*sum(h[k:j+1]),t-a[k]))
    return P

def rb(x):
    rate=Fraction(x['serializer_mbit_s'])/8000
    a,b=[expand(x[key]) for key in ('feed_a','feed_b')]
    f=[min(t,s) for (t,_),(s,_) in zip(a,b)]
    D=max(abs(t-s) for (t,_),(s,_) in zip(a,b))
    mem=x['memory_bytes']
    nominal,_,times=rep(x)
    envelope=max(sum(w for t,w in zip(f,mem) if t<C+D)-sum(mem[:j]) for j,C in enumerate(times))
    peak=max(rep(x,fed,erase)[0] for fed,erase in choices(x))
    a_only=rep(x,1,(1<<len(x['feed_b']))-1)[0]
    b_only=rep(x,0,(1<<len(x['feed_a']))-1)[0]
    need=req(x)
    budget=x.get('ram_budget_bytes')
    d=x.get('completion_deadline_ns')
    active=budget is not None or d is not None and any(z is not None for z in d)
    status='calculated' if not active else 'pass' if need is not None and 8000*rate>=need else 'fail'
    return dict(nominal=nominal,whole_feed_a_only=a_only,whole_feed_b_only=b_only,
                         worst_one_feed_omission=peak,uniform_skew_envelope_upper=envelope), need, status

def case(w,h,A,B,R,b=None,d=None):
    groups=lambda tuples:[dict(first=a,stop=z,arrival_ns=t) for a,z,t in tuples]
    return dict(schema_version=1,memory_bytes=w,service_work_bytes=h,feed_a=groups(A),
                feed_b=groups(B),serializer_mbit_s=R,ram_budget_bytes=b,completion_deadline_ns=d)

def fixtures():
    s=[(0,1,0),(1,2,8000)]
    yield 'exact equality',case([8,7],[1000,1000],s,s,'1000',8,[8000,16000])
    yield 'below equality',case([8,7],[1000,1000],s,s,'999.9999999999',8,[8000,16000])
    yield 'partial deadline',case([8,7],[1000,10**8],s,s,'1000',None,[8000,None])
    yield 'no deadlines, zero infimum',case([8,7],[1000,1000],s,s,'1000',15)
    yield 'no modeled checks',case([8,7],[1000,1000],s,s,'1000')
    yield 'no modeled check all nulls',case([8,7],[1000,1000],s,s,'1000',None,[None,None])
    yield 'no finite zero budget',case([8,7],[1000,1000],s,s,'1000',0)
    A=[(0,1,0),(1,2,16000),(2,3,32000)]; B=[(0,1,64000),(1,2,80000),(2,3,96000)]
    yield 'false whole-route pass',case([1]*3,[1000]*3,A,B,'1000',2)
    yield 'false whole-route pass under infinite rate',case([1]*3,[1000]*3,A,B,'1000000',2)
    yield 'whole-route not max, just fits',case([1]*3,[1000]*3,A,B,'1000',3)
    A=[(0,2,0),(2,3,40000)]
    B=[(0,1,80000),(1,2,800000),(2,3,808000)]
    yield 'physical datagram capacity',case([1]*3,[1000]*3,A,B,'1000',2)
    yield 'minimum rate equality at 200 Mbps',case([1]*3,[1000]*3,A,B,'200',2)
    yield 'minimum rate slightly under 200 Mbps',case([1]*3,[1000]*3,A,B,'199.9999999999',2)
    yield 'negative clocks with same-time tie',case([3,7],[2,4],[(0,1,-20),(1,2,0)],[(0,1,-20),(1,2,0)],'800',7)
    yield 'skewed empty residence deadline',case([3,7],[2,4],[(0,1,-20),(1,2,-10)],[(0,1,0),(1,2,0)],'800',100,[-2,None])

def generate(seed,count):
    rng=random.Random(seed)
    for q in range(count):
        n=rng.randint(1,7)
        groups=[]
        for f in range(2):
            z=0; g=[]
            while z<n:
                there=min(n,z+rng.randint(1,4))
                g.append((z,there,1000*rng.randint(-17,87)))
                z=there
            groups.append(g)
        h=[rng.randint(1,10) for _ in range(n)];w=[rng.randint(1,11) for _ in range(n)]
        d=None if rng.random()<.4 else [None if rng.random()<.5 else rng.randint(-20000,150000) for _ in range(n)]
        b=None if rng.random()<.3 else rng.randint(0,sum(w)+2)
        rate=rng.choice(['0.001','1','7999.125','8000','8001','0.0123','189.09','1000.00'])
        yield f'generated {q}',case(w,h,*groups,rate,b,d)

# Black-box runner; argument is the actual CLI's path, cases sent over stdin.
import ast,copy,hashlib,json,os,subprocess,sys,tempfile,shutil
from pathlib import Path
from collections import Counter
PIN="1e12c6be2006e722e2ce4f55b106da78e5860e5932be3b5d5ea215c40a644296"

def launch(cli, case_text=None, args=('-',)):
    p=subprocess.run([sys.executable,'-B',str(cli),*args],input=case_text,
                     capture_output=True,encoding='utf-8',check=False,timeout=30)
    return p

def fq(x):
    assert type(x) is str,(type(x),x)
    return Fraction(x)

def witness(x, claim):
    if claim is None:return (None,0)
    assert claim['feed'] in ('A','B')
    side=int(claim['feed']=='B'); groups=x['feed_b' if side else 'feed_a']
    g=claim['datagram_index']; assert type(g) is int and 0<=g<len(groups)
    assert groups[g]['first']==claim['first_record'] and groups[g]['stop']==claim['stop_record_exclusive']
    return side,1<<g

def check(cli, label, c):
    expected, need, status=rb(c)
    p=launch(cli,json.dumps(c,allow_nan=False))
    assert p.returncode==int(status=='fail') and not p.stderr,(label,p.returncode,p.stderr,p.stdout[:280])
    a=json.loads(p.stdout)
    assert a['schema_version']==1 and a['status']==status and a['record_count']==len(c['memory_bytes']),(label,a)
    assert a['physical_datagram_counts']=={'A':len(c['feed_a']),'B':len(c['feed_b'])},(label,a)
    rate=Fraction(c['serializer_mbit_s'])/8000
    assert fq(a['serializer']['exact_mbit_s'])==8000*rate and fq(a['serializer']['exact_bytes_per_ns'])==rate
    peaks=a['peak_resident_bytes']
    for k in expected:
        if k!='uniform_skew_envelope_upper':
            assert type(peaks[k]) is int and expected[k]==peaks[k],(label,k,peaks[k],expected[k],c)
    A,B=[expand(c[k]) for k in ('feed_a','feed_b')]
    f=[min(t,t2) for (t,_),(t2,_) in zip(A,B)]
    D=max(abs(t-t2) for (t,_),(t2,_) in zip(A,B))
    window=max((sum(c['memory_bytes'][j] for j,q in enumerate(f) if t-D<q<=t) for t in f),default=0)
    assert fq(a['uniform_copy_skew_ns'])==D
    assert peaks['uniform_skew_envelope_upper'] in (expected['uniform_skew_envelope_upper'],expected['nominal']+window),(label,'skew',peaks,expected,window)
    claim=a['worst_peak_witness']; side,mask=witness(c,claim['omitted_datagram'])
    count,ar,done=rep(c,side,mask)
    t=fq(claim['time_ns']); i=claim['first_uncompleted_record']; k=claim['controlling_record']
    assert claim['verified'] is True and claim['observation']=='just_before'
    assert 0<=k<=i<len(done) and t==done[i] and ar[k]+sum(c['service_work_bytes'][k:i+1])/rate==t
    assert count==peaks['worst_one_feed_omission']==claim['independent_replayed_peak_bytes']==sum(w for x,y,w in zip(ar,done,c['memory_bytes']) if x<t<=y),(label,'witness',a)
    cap=c.get('ram_budget_bytes')
    cs=a['constraints']; assert cs['ram_budget_bytes']==cap and cs['ram_passed']==(None if cap is None else count<=cap)
    d=c.get('completion_deadline_ns'); active=[(i,t) for i,t in enumerate(d or []) if t is not None]
    dr=cs['deadlines']; assert dr['declared']==len(active)
    if not active:
        assert dr['violations']==0 and dr['passed'] is None and dr['tightest'] is None
    else:
        cd=[max(rep(c,s,m)[2][i] for s,m in choices(c)) for i,_ in active]
        gaps=[y-end for end,(_,y) in zip(cd,active)]
        viol=sum(x<0 for x in gaps)
        assert dr['violations']==viol and dr['passed'] is (not viol)
        dwt=dr['tightest']; i=dwt['record']; t=dict(active)[i]
        sg=witness(c,dwt['omitted_datagram'])
        cdi=rep(c,*sg)[2][i]
        assert fq(dwt['deadline_ns'])==t and fq(dwt['worst_completion_ns'])==cdi and fq(dwt['slack_ns'])==min(gaps)==t-cdi and dwt['witness_replayed'] is True,(label,'deadline',a)
    inv=a['minimum_serializer']
    if status=='calculated':
        assert inv is None
    elif need is None:
        assert inv['status']=='no_finite_rate' and inv['exact_mbit_s'] is None and inv['exact_bytes_per_ns'] is None,(label,'infeasible',a,c)
    else:
        assert inv['status']==('finite' if need else 'zero_infimum') and fq(inv['exact_mbit_s'])==need and fq(inv['exact_bytes_per_ns'])==need/8000,(label,'minimum',need,a,c)

    if inv is not None and (need is None or need>0):
        record=inv['witness']
        assert record is not None and record["verified"] is True
        i=record["prefix_end_record"]; k=record["controlling_record"]
        assert 0<=k<=i<len(c["memory_bytes"])
        side,mask=witness(c,record["omitted_datagram"])
        _,ar,_=rep(c,side,mask)
        cut=fq(record["latest_completion_ns"]); driver=fq(record["controlling_arrival_ns"])
        assert driver==ar[k] and record["required_prefix_work_bytes"]==sum(c["service_work_bytes"][k:i+1])
        if inv["limiting_constraint"]=="completion_deadlines":
            assert cut==d[i]
        else:
            assert inv["limiting_constraint"]=="ram_budget"
            lim=cap+sum(c["memory_bytes"][:i])
            def crosses(at,seq):
                return sum(w for t,w in zip(seq,c["memory_bytes"]) if t<at)<=lim<sum(w for t,w in zip(seq,c["memory_bytes"]) if t<=at)
            assert crosses(cut,ar) or (need is None and crosses(cut,f)
                         and sum(w for t,w in zip(ar,c["memory_bytes"]) if t<=max(cut,max(ar[:i+1])))>lim),(label,'rate cutoff',record,c)
        if need is None:
            assert driver>=cut
        else:
            assert cut==rep(c,side,mask,R=need/8000)[2][i]
            for x,m in choices(c):
                pk,_,cr=rep(c,x,m,R=need/8000)
                assert cap is None or pk<=cap
                assert d is None or all(t is None or end<=t for t,end in zip(d,cr))
            # Nudging rate below the bound must violate the active witness cutoff.
            assert rep(c,side,mask,R=need*Fraction(9999,10000)/8000)[2][i]>cut

def invalids(cli, valid):
    instead=dict(valid)
    inputs=[b'',b'\xff',b'{"schema_version": 1, "schema_version": 1}',b'[]', b'{K}',b'{"x":NaN}']
    for k,v in [('schema_version',True),('schema_version',1.0),('schema_version',2),
        ('memory_bytes',[]),('memory_bytes',[True,7]),('service_work_bytes',[1000,0]),
        ('service_work_bytes',[1000]),('ram_budget_bytes',-1),('ram_budget_bytes',False),
        ('completion_deadline_ns',[1]),('completion_deadline_ns',[True,None]),
        ('serializer_mbit_s',800),('serializer_mbit_s','1.2e3'),('serializer_mbit_s','0'),
        ('serializer_mbit_s',' 1000'),('serializer_mbit_s','1/0'),('serializer_mbit_s','１'),
        ('feed_a',[{'first':0,'stop':1,'arrival_ns':0}]),
        ('feed_b',[{'first':0,'stop':1,'arrival_ns':0},{'first':0,'stop':2,'arrival_ns':100}]),
        ('feed_b',[{'first':0,'stop':2,'arrival_ns':True}]),
        ('feed_b',[{'first':0,'stop':2,'arrival_ns':0,'DEBUG_DO_NOT_ECHO_77':'SECRET_MARKER'}]),
        ('DEBUG_DO_NOT_ECHO_77','SECRET_MARKER')]:
        m=copy.deepcopy(valid);m[k]=v;inputs.append(json.dumps(m).encode())
    b=json.dumps(valid).encode();inputs.append(b.replace(b'"first": 0',b'"first": 0, "first":0',1))
    for a in inputs:
        p=subprocess.run([sys.executable,'-B',str(cli),'-'],input=a,capture_output=True,timeout=30)
        assert p.returncode==2 and not p.stdout and p.stderr and b'SECRET_MARKER' not in p.stderr and b'DEBUG_DO_NOT_ECHO_77' not in p.stderr,(a,p)
    for args in [('NO_REAL_PRIVATE_INPUT_7721.json',),('https://example.invalid/NO_REAL_PRIVATE_INPUT_7721',),('--NO_REAL_PRIVATE_INPUT_7721',)]:
        p=launch(cli,args=args)
        assert p.returncode==2 and not p.stdout and p.stderr and 'NO_REAL_PRIVATE_INPUT_7721' not in p.stderr,(p,)
    return len(inputs)+3

def main():
    # With no argument, run against the sibling CLI. An explicit path is optional.
    options=[a for a in sys.argv[1:] if not a.startswith("--")]
    cli=(Path(options[0]) if options else Path(__file__).with_name("receiver_sizing_cli.py")).resolve()
    ref=cli.parent.parent/'paired_grouped_serializer_oracle.py'
    assert hashlib.sha256(ref.read_bytes().replace(b'\r\n',b'\n')).hexdigest()==PIN
    imports=set()
    for p in [cli,ref]:
        for n in ast.walk(ast.parse(p.read_text())):
            if isinstance(n,ast.ImportFrom):imports.add(n.module)
            if isinstance(n,ast.Import):imports.update(x.name for x in n.names)
    assert imports <= {'__future__','argparse','bisect','collections','dataclasses','fractions','importlib.util','hashlib','json','pathlib','re','sys','types'},imports
    count=0
    valid=list(fixtures())[0][1]
    for label,c in list(fixtures())+list(generate(87,60)):
        check(cli,label,c);count+=1
    rational={**valid,'serializer_mbit_s':'46080/67'}
    check(cli,'exact rational rate syntax',rational);count+=1
    print(count,'exact end-to-end cases passed, including direct full-subset peak/inversion/deadline/witness')
    print(invalids(cli,valid),'invalid/schema/path cases rejected privately')
    # tmp layout is independent and does not alter any candidate artifact.
    with tempfile.TemporaryDirectory(prefix='receiver-cli-replay-') as t:
        folder=Path(t); (folder/'workbench').mkdir()
        local=folder/'workbench'/cli.name
        shutil.copy2(cli,local)
        p=launch(local,json.dumps(valid))
        assert p.returncode==2 and not p.stdout and 'solver' in p.stderr.lower()
        (folder/ref.name).write_bytes(ref.read_bytes().replace(b'\n',b'\r\n'))
        check(local,'clean folder with exact Windows line endings',valid)
        (folder/ref.name).write_text("raise RuntimeError('SOURCE_MUST_NOT_EXECUTE')\n")
        p=launch(local,json.dumps(valid))
        assert p.returncode==2 and not p.stdout and 'solver' in p.stderr.lower() and 'SOURCE_MUST_NOT_EXECUTE' not in p.stderr
        print('isolated package, missing parent, CRLF known source, and changed unexecuted parent passed')

if __name__=='__main__':main()
