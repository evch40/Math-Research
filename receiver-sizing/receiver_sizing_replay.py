#!/usr/bin/env python3
"""Public *historical offline* MoldUDP64 A/B sample, engineering metadata only.
Pass two local .pcap/.pcap.zst paths or the explicitly listed Databento sample files.
Only packet timestamps, lengths, Mold framing and optional SIP time are examined.
No live traffic, connections to feed endpoints, private PCAP uploads, or content output.
"""
import argparse, collections as C, concurrent.futures, json, pathlib, struct, io, sys
import gzip
import hashlib
if not __debug__:
    sys.exit("Run without Python optimization (-O or PYTHONOPTIMIZE); validation assertions must remain enabled.")
try:
    import zstandard
    import numpy as np
    from array_check import run as size_lane
except Exception:
    sys.exit("Required replay dependencies are unavailable (NumPy, zstandard, or the supplied array checker).")

class ValidationError(Exception):
    """An authored, redaction-safe user-facing validation message."""

class SafeArgumentParser(argparse.ArgumentParser):
    def error(self, message):
        self.exit(2,"Invalid options. Run with --help for the required local-input arguments.\n")

DT=np.dtype([("id","<i4"),("a","<u8"),("d","<i8"),("n","<u2"),
             ("pA","<i4"),("pB","<i4"),("nA","<u2"),("nB","<u2")])
PACK=struct.Struct("<iQqHiiHH")
assert DT.itemsize==PACK.size==34
KEYS=("exact_bytes","pristine_bytes","worst_whole_route_bytes",
      "independent_record_upper","global_lag_upper")
def sizes(encoder,packed,rates,extra):
    for lane in range(len(packed)):encoder[lane].close()
    table=[(r,0) for r in rates]+([(1000,extra)] if extra else [])
    sums={v:{k:0 for k in KEYS} for v in table}
    maxima={v:{k:0 for k in KEYS} for v in table}
    counts=C.Counter()
    for pp in packed:
        pp.seek(0)
        with gzip.GzipFile(fileobj=pp,mode="rb") as f:
            tmp=f.read()
        rows=np.frombuffer(tmp,dtype=DT).copy(); del tmp
        if not len(rows):raise ValidationError("at least one published lane has no matches")
        rows.sort(order="id")
        ids=rows["id"].astype(np.int64)
        if np.any(np.diff(ids)!=1):
            raise ValidationError("matched logical IDs are not contiguous; no deterministic sizing claim")
        aa=rows["pA"].astype(np.int64); ba=rows["pB"].astype(np.int64)
        left=np.flatnonzero((aa==ids)&(ba==ids))
        right=np.flatnonzero((aa+rows["nA"]==ids+1)&(ba+rows["nB"]==ids+1))
        if not len(left) or not len(right) or int(left[0])>int(right[-1]):
            raise ValidationError("no common complete packet cohort")
        l=int(left[0]); u=int(right[-1])+1; n=u-l
        counts["leading_matched_but_unsized_rows"]+=l
        counts["trailing_matched_but_unsized_rows"]+=len(rows)-u
        counts["fully_paired_complete_group_rows"]+=n
        lo=ids[l]
        x=np.empty((n,8),dtype=np.int64)
        x[:,0]=ids[l:u]-lo
        x[:,1]=rows["a"][l:u].astype(np.int64)
        x[:,2]=x[:,1]+rows["d"][l:u]
        x[:,3]=rows["n"][l:u]
        x[:,4]=aa[l:u]-lo; x[:,5]=ba[l:u]-lo
        x[:,6]=rows["nA"][l:u]; x[:,7]=rows["nB"][l:u]
        del rows, ids, aa,ba,left,right
        for rate,overhead in table:
            w=x[:,3]+overhead if overhead else None
            try:
                v=size_lane(x,rate,w=w,trace_replay=True)
            except Exception:
                raise ValidationError("Independent capacity verification failed; no aggregate report emitted.") from None
            assert all(isinstance(v[k],(int,np.integer)) for k in KEYS)
            for k in KEYS:
                value=int(v[k]); sums[rate,overhead][k]+=value
                maxima[rate,overhead][k]=max(maxima[rate,overhead][k],value)
        pp.close()
    return {"boundary_accounting":dict(counts),"sizing":[
        {"rate_decimal_mbit_s":rate,"descriptor_bytes_per_resident_message":add,
         "largest_individual_lane_bytes":maxima[rate,add],"dedicated_per_lane_sum_bytes":sums[rate,add]}
        for rate,add in table]}

def archive_provenance(path):
    a=pathlib.Path(path)
    if not a.is_file():raise ValidationError("supply a readable local file")
    with a.open("rb") as f:h=hashlib.file_digest(f,"sha256").hexdigest()
    return {"bytes":a.stat().st_size,"sha256":h}


p=SafeArgumentParser()
p.add_argument("A",nargs="?");p.add_argument("B",nargs="?");p.add_argument("--self-test",action="store_true");p.add_argument("--prefix",type=int,default=25000)
p.add_argument("--margin-ns",type=int,default=5_000_000)
p.add_argument("--rates",nargs="+",type=int,default=[100,250,1000,10000])
p.add_argument("--descriptor-bytes",type=int,default=0,help="optional per-message storage byte overhead at 1000 Mbit/s; does not affect service work")
p.add_argument("--start-seconds",type=float,default=0)
p.add_argument("--duration-seconds",type=float,default=600)
args=p.parse_args()
if not args.self_test and not (args.A and args.B):p.error("supply two local input files, or --self-test")
if any(not 1<=r<=1000000 for r in args.rates):p.error("rates must be decimal Mbit/s integers in 1..1,000,000")
if not 0<=args.descriptor_bytes<=65535:p.error("descriptor bytes must be in 0..65,535")
args.rates=list(dict.fromkeys(args.rates))

def open_sample(s):
    if s in TEST:
        stream=io.BytesIO(TEST[s])
        return None,stream,stream
    if "://" in s:
        raise ValidationError("open only an already obtained local PCAP")
    stream=pathlib.Path(s).open("rb")
    if stream.peek(4)[:4]==bytes.fromhex("28b52ffd"):
        return None,stream,zstandard.ZstdDecompressor().stream_reader(stream)
    return None,stream,stream
TEST={}

def decoded(s):
    proc,raw,stream=open_sample(s)
    try:
        m=stream.read(24)
        mag={bytes.fromhex("d4c3b2a1"):("<",1000),bytes.fromhex("a1b2c3d4"):(">",1000),
             bytes.fromhex("4d3cb2a1"):("<",1),bytes.fromhex("a1b23c4d"):(">",1)}
        if len(m)!=24 or m[:4] not in mag:
            raise ValidationError("not classic PCAP or insufficient downloaded prefix")
        e,mult=mag[m[:4]]
        if (struct.unpack_from(e+"I",m,20)[0]&0xffff)!=1:
            raise ValidationError("expected Ethernet linktype")
        cnt=C.Counter()
        out=C.defaultdict(dict); flows=C.defaultdict(set); boundaries=C.defaultdict(set); file_first=None
        first_offset=int(args.start_seconds*1e9); last_offset=int((args.start_seconds+args.duration_seconds)*1e9)
        while cnt["mold_datagrams"]<args.prefix:
            ph=stream.read(16)
            if len(ph)!=16:break
            sec,fine,n,l=struct.unpack(e+"IIII",ph)
            if n>1024*1024: raise ValidationError("oversize frame or corrupt PCAP")
            b=stream.read(n)
            if len(b)!=n:break
            t=sec*1_000_000_000+fine*mult
            if file_first is None: file_first=t
            if t<file_first+first_offset:continue
            if t>file_first+last_offset:break
            cnt["frames"]+=1
            if n<14:continue
            proto=int.from_bytes(b[12:14],"big");pos=14
            while proto in (0x8100,0x88a8,0x9100) and pos+4<=n:
                proto=int.from_bytes(b[pos+2:pos+4],"big");pos+=4
            if proto!=0x0800 or pos+20>n or b[pos+9]!=17:continue
            if int.from_bytes(b[pos+6:pos+8],"big")&0x3FFF:continue
            ip0=pos;pos+=(b[pos]&15)*4
            if pos+8>n:continue
            udp=struct.unpack_from(">H",b,pos+4)[0]
            if udp<28 or pos+udp>n: continue
            flow=(b[ip0+16:ip0+20],b[pos+2:pos+4])
            u=b[pos+8:pos+udp]
            session=u[:10]
            first,num=struct.unpack_from(">QH",u,10)
            if any(not ((48<=x<=57) or (65<=x<=90) or x==32) for x in session):continue
            if num in (0,65535):
                if len(u)==20: cnt["heartbeat_or_session_end"]+=1
                continue
            if num>(len(u)-20)//2:continue
            off=20; rows=[]
            for i in range(num):
                if off+2>len(u):break
                ln=struct.unpack_from(">H",u,off)[0];off+=2
                if ln<29 or off+ln>len(u):break
                # Published SIP receive-independent timestamp, a validation field only.
                sip=struct.unpack_from(">Q",u,off+5)[0]
                rows.append((ln,sip));off+=ln
            if len(rows)!=num or off!=len(u): cnt["mold_candidate_rejected"]+=1;continue
            cnt["mold_datagrams"]+=1
            if num>1:cnt["multi_message_datagrams"]+=1
            cnt["last_t"]=t
            flows[session].add(flow)
            boundaries[(session,flow)].add((first,num))
            dst=out[(session,flow)]
            for j,(ln,sip) in enumerate(rows):
                item=(t,ln,sip,first,num)
                old=dst.get(first+j)
                if old is not None:
                    cnt["same_leg_duplicates"]+=1
                    if old[1:3]!=item[1:3] :cnt["same_leg_id_metadata_disagreement"]+=1
                if old is None or t<old[0]:dst[first+j]=item
        if cnt["mold_datagrams"]==0: raise ValidationError("no usable MoldUDP64 payload frames in archive prefix")
        return cnt,out,boundaries,mult
    finally:
        stream.close()
        raw.close()
        if proc is not None:
            if proc.poll() is None:proc.terminate()
            proc.wait()

def score(a,b):
    equal=0; tot=0
    if len(a)>len(b):a,b=b,a
    for k,x in a.items():
        y=b.get(k)
        if y is not None:
            tot+=1
            equal += x[1:3]==y[1:3]
    return equal,tot

def pair(aa,bb):
    # Test every captured lane pair by metadata IDs, lengths, and sender-time consistency.
    # Keep only mutual and decisively unique maximum, no use of destination addresses in output.
    s={i:{j:(score(x,y) if i[0]==j[0] else (0,0)) for j,y in bb.items()} for i,x in aa.items()}
    match=[]
    for i,ss in s.items():
        ranks=sorted(ss.items(),key=lambda q:q[1],reverse=True)
        j,(best,w)=ranks[0]
        j2,jw=ranks[1][1] if len(ranks)>1 else (0,0)
        others=sorted([val[j][0] for other,val in s.items() if other!=i],reverse=True)
        if best<min(100,len(aa[i])//4,len(bb[j])//4) or best<=0:continue
        if w>best or best<=8*max(j2,*others,0):continue
        match.append((i,j,best))
    pairedA={k:aa[i] for k,(i,j,b) in enumerate(match)}
    pairedB={k:bb[j] for k,(i,j,b) in enumerate(match)}
    return match



def iter_records(s, tracks):
    proc,raw,stream=open_sample(s)
    m=stream.read(24)
    mag={bytes.fromhex("d4c3b2a1"):("<",1000),bytes.fromhex("a1b2c3d4"):(">",1000),
         bytes.fromhex("4d3cb2a1"):("<",1),bytes.fromhex("a1b23c4d"):(">",1)}
    if len(m)!=24 or m[:4] not in mag:raise ValidationError("missing classic PCAP in full scan")
    e,mult=mag[m[:4]]
    if (struct.unpack_from(e+"I",m,20)[0]&0xffff)!=1:raise ValidationError("not Ethernet")
    previous=-1
    try:
        while True:
            ph=stream.read(16)
            if not ph: break
            if len(ph)!=16:raise ValidationError("truncated record header")
            sec,fine,n,orig=struct.unpack(e+"IIII",ph)
            if n>1024*1024:raise ValidationError("oversize frame")
            b=stream.read(n)
            if len(b)!=n:raise ValidationError("truncated frame")
            t=sec*1_000_000_000+fine*mult
            if n<14:continue
            proto=int.from_bytes(b[12:14],"big");pos=14
            while proto in (0x8100,0x88a8,0x9100) and pos+4<=n:
                proto=int.from_bytes(b[pos+2:pos+4],"big");pos+=4
            if proto!=0x0800 or pos+20>n or b[pos+9]!=17 or int.from_bytes(b[pos+6:pos+8],"big")&0x3FFF:continue
            ip0=pos;pos+=(b[pos]&15)*4
            if pos+8>n:continue
            udp=struct.unpack_from(">H",b,pos+4)[0]
            if udp<28 or pos+udp>n: continue
            flow=(b[ip0+16:ip0+20],b[pos+2:pos+4])
            u=b[pos+8:pos+udp]; session=u[:10]
            if any(not ((48<=x<=57) or (65<=x<=90) or x==32) for x in session):continue
            first,num=struct.unpack_from(">QH",u,10)
            if num in (0,65535) or num>(len(u)-20)//2:continue
            off=20; rows=[]
            for i in range(num):
                if off+2>len(u):break
                ln=struct.unpack_from(">H",u,off)[0];off+=2
                if ln<29 or off+ln>len(u):break
                sip=struct.unpack_from(">Q",u,off+5)[0]
                rows.append((ln,sip));off+=ln
            if len(rows)!=num or off!=len(u):continue
            if (session,flow) not in tracks:raise ValidationError("additional valid lane/session outside first-window mapping")
            if t<previous: raise ValidationError("capture timestamp inversion: no all-window merge claimed")
            previous=t
            yield t,tracks[(session,flow)],first,num,rows
    finally:
        stream.close();raw.close()
        if proc is not None:
            if proc.poll() is None:proc.terminate()
            proc.wait()

def load_all(a,b):
    import heapq
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        qa,qb=pool.map(decoded,[a,b])
    pairs=pair(qa[1],qb[1]); N=len(pairs)
    if N!=len(qa[1]) or N!=len(qb[1]):raise ValidationError("not all lanes matched")
    keysA={i:k for k,(i,j,n) in enumerate(pairs)}
    keysB={j:k for k,(i,j,n) in enumerate(pairs)}
    def tag(leg,z):
        for t,c,seq,n,data in z:yield t,leg,c,seq,n,data
    counts=C.Counter();pending=[{},{}];diffhist=C.Counter()
    memory=[io.BytesIO() for _ in pairs]
    encoder=[gzip.GzipFile(fileobj=stream,mode="wb",mtime=0) for stream in memory]
    blocks=[bytearray() for _ in pairs]
    orig=None; positions=[None]*N
    lanes=[[[None,None,None,None] for _ in pairs] for _ in (0,1)]
    for t,leg,c,seq,num,rows in heapq.merge(tag(0,iter_records(a,keysA)),tag(1,iter_records(b,keysB))):
        if orig is None:orig=t
        if positions[c] is None:positions[c]=seq
        counts[f"p{leg}"]+=1; counts[f"multi_p{leg}"]+=num>1
        prev0,prev,min_t,max_t=lanes[leg][c]
        if prev0 is not None and seq!=prev+1:counts[f"gaps_or_overlap_p{leg}"]+=1
        lanes[leg][c]=[seq if prev0 is None else prev0,max(seq+num-1,prev or 0),t if min_t is None else min_t,t]
        for j,(ln,sip) in enumerate(rows):
            key=(c,seq+j)
            m=pending[1-leg].pop(key,None)
            if m is None:
                if key in pending[leg]:counts[f"same_leg_duplicates_p{leg}"]+=1
                else:pending[leg][key]=(t,ln,sip,seq,num)
            else:
                to,ll,so,ss,nn=m
                if ll!=ln or so!=sip:raise ValidationError("same lane+sequence inconsistent length or source timing")
                delta=t-to if leg==1 else to-t
                diffhist[delta]+=1
                counts["different_packet_boundaries"]+= (seq,num)!=(ss,nn)
                counts["both"]+=1
                off=positions[c]
                an,ap,ac=(t,seq,num) if leg==0 else (to,ss,nn)
                bp,bc=(ss,nn) if leg==0 else (seq,num)
                blocks[c]+=PACK.pack(seq+j-off,an-orig,delta,ln,ap-off,bp-off,ac,bc)
                if len(blocks[c])>=65536:
                    encoder[c].write(blocks[c]); blocks[c].clear()
        counts["peak_pairing_records_not_receiver_buffer"]=max(counts["peak_pairing_records_not_receiver_buffer"],len(pending[0])+len(pending[1]))
    for leg in (0,1):
        other=1-leg
        counts[f"only_{leg}"]=len(pending[leg])
        counts[f"only_{leg}_inside_other_time_and_seq_ranges"]=sum(
            lanes[other][c][2]+args.margin_ns<=z[0]<=lanes[other][c][3]-args.margin_ns
            and lanes[other][c][0]<=k<=lanes[other][c][1] for (c,k),z in pending[leg].items())
    def percentile(p):
        k=(sum(diffhist.values())-1)*p//100
        for x,n in sorted(diffhist.items()):
            if k<n:return x
            k-=n
    if counts["only_0_inside_other_time_and_seq_ranges"] or counts["only_1_inside_other_time_and_seq_ranges"]:
        raise ValidationError("one-leg omissions within complete common observation; sizing contract needs an initially paired cohort")
    for c,e in enumerate(encoder):
        e.write(blocks[c]);blocks[c].clear()
    opt=sizes(encoder,memory,args.rates,args.descriptor_bytes)
    # Concise aggregate counts only; no output of checker witness, per-record timings, lanes, or IDs.
    flags={key:int(v) for key,v in counts.items() if key!="peak_pairing_records_not_receiver_buffer"}
    opt["boundary_accounting"]["unpaired_edge_unsized_rows"]=counts["only_0"]+counts["only_1"]
    return dict(lanes=N,counts=flags,**opt)
def synthetic_pcap(records):
    result=bytearray(struct.pack("<IHHIIII",0xa1b23c4d,2,4,0,0,65535,1))
    eth=b"\x00"*12+b"\x08\x00"
    # No market records: only dummy 29-byte messages with a timing identifier used to validate the join.
    for stamp,index,num in records:
        u=b"SYNTH00001"+struct.pack(">QH",index,num)
        for k in range(num):
            msg=b"\x00"*5+struct.pack(">Q",1_000_000+index+k)+b"\x00"*16
            u+=struct.pack(">H",len(msg))+msg
        ip=b"\x45\x00"+struct.pack(">H",28+len(u))+b"\x00"*4+b"\x40\x11\x00\x00"+b"\xc0\x00\x02\x01"+b"\xc0\x00\x02\x02"
        frame=eth+ip+struct.pack(">HHHH",1,2,len(u)+8,0)+u
        result.extend(struct.pack("<IIII",1,stamp,len(frame),len(frame)));result.extend(frame)
    return bytes(result)

def main():
    if args.self_test:
        TEST["a"]=synthetic_pcap([(10_000_000,10,2),(20_000_000,12,1),(30_000_000,13,1),(40_000_000,14,1)])
        TEST["b"]=synthetic_pcap([(11_000_000,10,1),(13_000_000,11,1),(21_000_000,12,1),(31_000_000,13,2)])
        result=load_all("a","b")
        assert result["lanes"]==1 and result["counts"]["both"]==5 and result["counts"]["different_packet_boundaries"]==4
        assert result["boundary_accounting"]["fully_paired_complete_group_rows"]==5
        assert all(t["largest_individual_lane_bytes"]["exact_bytes"]==
                   2*(29+t["descriptor_bytes_per_resident_message"]) for t in result["sizing"])
        # Left edge cuts one A group and right edge cuts one B group.
        TEST["c"]=synthetic_pcap([(99_000_000,10,2),(100_000_000,12,1),
                                  (109_000_000,13,2),(150_000_000,15,1)])
        TEST["d"]=synthetic_pcap([(101_000_000,11,1),(108_000_000,12,1),
                                  (119_000_000,13,1),(129_000_000,14,1),(151_000_000,15,2)])
        edge=load_all("c","d")
        assert edge["counts"]["both"]==5 and edge["boundary_accounting"]=={
            "leading_matched_but_unsized_rows":1,"trailing_matched_but_unsized_rows":1,
            "fully_paired_complete_group_rows":3,"unpaired_edge_unsized_rows":2}
        print("synthetic metadata-only, exact RAM, and joint boundary tests passed")
    else:
        inputs={leg:archive_provenance(path) for leg,path in zip(("A","B"),(args.A,args.B))}
        print(json.dumps({"sources":inputs,**load_all(args.A,args.B)},indent=2))


if __name__=="__main__":
    try:
        main()
    except ValidationError as error:
        sys.exit(str(error))
    except KeyboardInterrupt:
        sys.exit("Replay interrupted; no aggregate report emitted.")
    except Exception:
        sys.exit("Replay failed to read or validate its local inputs; no aggregate report emitted.")
