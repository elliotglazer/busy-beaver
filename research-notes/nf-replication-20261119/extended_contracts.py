"""Independent finite arithmetic-return and address-carry interface checks.

Specifications translated from P194ArithmeticReturnFinite and P194CarryFinite;
durations and outputs are recomputed, not loaded from the author's receipts.
"""
from pathlib import Path
from collections import Counter
import argparse,ctypes as c,hashlib,json
import phase_search as p

root=Path(__file__).resolve().parent
ap=argparse.ArgumentParser();ap.add_argument('--table',required=True);ap.add_argument('--sites',required=True);ap.add_argument('--output',required=True)
args=ap.parse_args();tp=root/args.table;sp=root/args.sites
names,ids,tab=p.load_table(tp);sites=json.loads(sp.read_bytes());pc={x[0]:i for i,x in enumerate(sites)}
depth=max(map(len,pc));offset=16;cases=[];kinds=[];counts=Counter()
assert depth+offset+4<64
cursor=0
for path,op,arg in sites:
    low=int(path,2)<<(depth-len(path));assert low==cursor
    cursor=low+(1<<(depth-len(path)))
    if op in ('CI','CD'):assert 0<=arg<9
assert cursor==1<<depth
assert sum(op=='CD' and path.endswith('1') for path,op,arg in sites)==1
def bits(path,delta=0):return (1<<(offset+delta-1))|sum(int(b)<<(offset+delta+i) for i,b in enumerate(path))
def config(q,h,t):return ids[q],offset+h,t
def add(kind,a,b,left,right):
    cases.append((a,b,left+offset,right+offset));kinds.append(kind);counts[kind]+=1
for path,op,arg in sites:
    n=len(path)
    assert '000000' not in path and not(op=='CI' and path.endswith('00000'))
    if op not in ('CI','CD'):continue
    for selected in (False,True):
        word=bits(path+('01' if selected else '11'))
        shift=n-5 if selected and op=='CD' and path.endswith('00000') else 0
        add('arithmetic_return',config('k:2',n-1+selected,word),config('d:0',shift,word),-9,n+2)
    for zero in (False,True):
        if zero and (op!='CD' or path.endswith('1')):continue
        base=p.cut(path,'0',1) if zero else path
        delta,nxt=p.advance(base)
        while nxt not in pc:
            nxt+='0';assert len(nxt)<=depth
        want=bits(nxt,delta);marker=want.bit_length()-1-offset
        assert 8+1+delta+len(nxt)<=52
        assert marker<n+(1 if zero else 2)-1
        add('carry_zero' if zero else 'carry_positive',config('k:302' if zero else 'k:4',n-1,bits(path)),config('k:6',marker+1,want),-9,n+(1 if zero else 2))
        add('carry_return',config('k:2',marker,want),config('d:0',delta,want),-9,n+(1 if zero else 2))
arr=(p.Scenario*len(cases))(*[p.Scenario(p.Config(*a),p.Config(*b),lo,hi) for a,b,lo,hi in cases])
native=c.CDLL(str(root/'phase_kernel.dll'));native.phases_check.argtypes=[c.POINTER(c.c_int),c.c_int,c.POINTER(p.Scenario),c.c_int,c.c_int];native.phases_check.restype=c.c_int
first=next((i for i,x in enumerate(cases) if not p.python_check(tab,x,512)),-1)
assert native.phases_check((c.c_int*len(tab))(*tab),len(tab)//2,arr,len(cases),512)==first
assert first==-1,(first,kinds[first],cases[first])
result={'states':len(tab)//2,'source_instructions':len(sites),'contracts':len(cases),'counts':dict(counts),'all_passed':True,
        'sha256':{f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in (tp,sp,Path(__file__))},
        'scope':'finite bounded-window identities checked independently by Python and C, not a full unbounded proof'}
(root/args.output).write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
