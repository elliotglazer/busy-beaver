"""Bounded whole-head reorderings with pure subtree donors, NF200 method."""
from pathlib import Path
from functools import cache
import sys,json,itertools,time,hashlib
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes\formula-encoding\pa196-backend')))
import baseline as e
SPANS=[(503,786),(786,1085),(1085,1381),(1381,1677),(1677,1908),(1908,2258)]
@cache
def shape(n):
    if n==1:return (0,)
    ans=[]
    def off(t,k):return t+k if isinstance(t,int) else (off(t[0],k),off(t[1],k))
    for k in range(1,n):
        for a in shape(k):
            for b in shape(n-k):ans.append((a,off(b,k)))
    return tuple(ans)
def arrange(t,xs):return xs[t] if isinstance(t,int) else (arrange(t[0],xs),arrange(t[1],xs))
def main():
    started=time.monotonic();donors={}
    def find(t,q=84,p=''):
        if p:donors.setdefault(t,q)
        if e.s.leaf(t):return
        for bit in (0,1):
            w,d,z=e.T[q,bit]
            if (w,d)==(bit,1):find(t[bit],z,p+str(bit))
    find(e.tree)
    base_physical=dict(e.T);base_reverse={(e.T[q,0],e.T[q,1]):q for q in sorted({q for q,b in e.T}) if q!=84}
    def compile(t):
        physical=dict(base_physical);reverse=dict(base_reverse);nextid=max(q for q,b in e.T)+1
        @cache
        def emit(t):
            nonlocal nextid
            if t in donors:return donors[t]
            if e.s.leaf(t):raise ValueError(('unsupported leaf',t))
            a,b=emit(t[0]),emit(t[1]);arcs=((0,1,a),(1,1,b))
            if arcs not in reverse:
                q=nextid;nextid+=1;reverse[arcs]=q;physical[q,0],physical[q,1]=arcs
            return reverse[arcs]
        root=emit(t);physical[84,0],physical[84,1]=physical[root,0],physical[root,1]
        seen=set();work=[74]
        while work:
            q=work.pop()
            if q==254 or q in seen:continue
            seen.add(q)
            for bit in(0,1):work.append(physical[q,bit][2])
        return {k:v for k,v in physical.items() if k[0] in seen},len(seen)
    forests=[e.sp.closed_forest(e.tree,a,b) for a,b in SPANS]
    best=999;records=[];hist={};unsupported={};tested=0;mode=0
    # Different fixed parenthesizations within each donor forest.
    for mode in range(3):
        hs=[]
        for xs in forests:
            sh=shape(len(xs));hs.append(arrange(sh[[0,len(sh)//2,len(sh)-1][mode]],xs))
        for order in itertools.permutations(range(6)):
            if time.monotonic()-started>115:break
            for sh in shape(6):
                if time.monotonic()-started>115:break
                t=e.sp.apply_closed_splices(e.tree,{(503,2258):arrange(sh,[hs[i] for i in order])})
                tested+=1
                try:T,n=compile(t)
                except ValueError as ex:
                    error=str(ex);unsupported[error]=unsupported.get(error,0)+1;continue
                hist[n]=hist.get(n,0)+1
                if n>=best:continue
                best=n;print(json.dumps({'count':n,'order':order,'mode':mode,'tested':tested}),flush=True)
                rows=e.s.sites(t);raw=e.s.compact(rows)
                name=f'pure-order-{n}';(ROOT/(name+'.sites.json')).write_bytes(raw)
                tab=''.join(f'{q} {b} {w} {"R" if d==1 else "L"} {z}\n' for q,b in sorted(T) for w,d,z in [T[q,b]])
                (ROOT/(name+'.native.tm')).write_bytes(tab.encode())
                records.append({'states':n,'order':order,'mode':mode,'shape':sh,'name':name,'metrics':e.s.metrics(t),'source_sha256':hashlib.sha256(raw).hexdigest(),'table_sha256':hashlib.sha256(tab.encode()).hexdigest()})
        if time.monotonic()-started>115:break
    out={'status':'NO_SUPPORTED_LITERAL_TABLE' if not records else 'MEASURED_LITERAL_TABLES_UNVERIFIED','tested':tested,'seconds':time.monotonic()-started,'best_physical_states':best if records else None,'records':records,'histogram':hist,'unsupported':unsupported,'source_change':'Permutation of complete six-head emission blocks; no mathematical axiom family changed. Logical enumeration-order adapter and runtime still required.'}
    (ROOT/'pure-donor-order-receipt.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True)
if __name__=='__main__':main()
