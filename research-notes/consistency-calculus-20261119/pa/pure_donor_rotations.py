"""NF200 pure-donor allocation for exact-word closed rotations, bounded search."""
from pathlib import Path
from functools import cache
import sys,json,time,hashlib
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes\formula-encoding\pa196-backend')))
import baseline as e
@cache
def flat(t):return (t,) if e.s.leaf(t) else flat(t[0])+flat(t[1])
def main():
    started=time.monotonic();donors={}
    def find(t,q=84,p=''):
        if p:donors.setdefault(t,q)
        if e.s.leaf(t):return
        for b in(0,1):
            w,d,z=e.T[q,b]
            if (w,d)==(b,1):find(t[b],z,p+str(b))
    find(e.tree)
    table=dict(e.T);reverse={(e.T[q,0],e.T[q,1]):q for q in sorted({q for q,b in e.T}) if q!=84};nextid=max(q for q,b in e.T)+1
    @cache
    def emit(t):
        nonlocal nextid
        if t in donors:return donors[t]
        if e.s.leaf(t):raise ValueError(('missing',t))
        a,b=emit(t[0]),emit(t[1]);arcs=((0,1,a),(1,1,b))
        if arcs not in reverse:
            q=nextid;nextid+=1;reverse[arcs]=q;table[q,0],table[q,1]=arcs
        return reverse[arcs]
    def count(t):
        qroot=emit(t);replace=(table[qroot,0],table[qroot,1]);seen=set();work=[74]
        while work:
            q=work.pop()
            if q==254 or q in seen:continue
            seen.add(q)
            for b in (0,1):work.append((replace[b] if q==84 else table[q,b])[2])
        return len(seen),{(q,b):replace[b] if q==84 else table[q,b] for q in seen for b in(0,1)}
    def rotations(t):
        # Only rotate three closed pieces; then every loop target remains internal.
        if e.s.leaf(t):return
        a,b=t
        if not e.s.leaf(a):
            x,y=a
            if all(e.s.boundary(z)==(0,0,False) for z in(x,y,b)):
                yield (x,(y,b)),''
        if not e.s.leaf(b):
            y,z=b
            if all(e.s.boundary(v)==(0,0,False) for v in(a,y,z)):
                yield ((a,y),z),''
        for u,p in rotations(a):yield (u,b),'0'+p
        for v,p in rotations(b):yield (a,v),'1'+p
    checked=set();beam=[(196,e.tree,[])];hist={};best=196;accepted=[];unsupported=0;tested=0;depths=[]
    for depth in range(1,4):
        pool=[]
        for _,t,history in beam:
            for u,path in rotations(t):
                if time.monotonic()-started>100:break
                if u in checked:continue
                checked.add(u);tested+=1
                try:n,T=count(u)
                except ValueError:unsupported+=1;continue
                hist[n]=hist.get(n,0)+1;pool.append((n,u,history+[path]))
                if n>=best:continue
                assert flat(u)==flat(e.tree)
                rr=e.s.sites(u);assert e.s.graph_intervals(rr)==e.s.graph_intervals(e.rows)
                best=n;name=f'pure-rotation-{n}'
                raw=e.s.compact(rr);(ROOT/(name+'.sites.json')).write_bytes(raw)
                text=''.join(f'{q} {b} {w} {"R" if d==1 else "L"} {z}\n'for q,b in sorted(T)for w,d,z in[T[q,b]])
                (ROOT/(name+'.native.tm')).write_bytes(text.encode())
                record={'name':name,'states':n,'depth':depth,'history':history+[path],'source_sha256':hashlib.sha256(raw).hexdigest(),'native_sha256':hashlib.sha256(text.encode()).hexdigest(),'metrics':e.s.metrics(u)}
                accepted.append(record);print(json.dumps(record),flush=True)
            if time.monotonic()-started>100:break
        pool.sort(key=lambda x:(x[0],len(x[2])));beam=pool[:12]
        depths.append({'depth':depth,'pool':len(pool),'best':beam[0][0] if beam else None})
        print(json.dumps(depths[-1]),flush=True)
        if not beam or time.monotonic()-started>100:break
    out={'status':'BOUNDED_LITERAL_COUNT_SEARCH_NOT_ACCEPTANCE','tested':tested,'unsupported':unsupported,'histogram':hist,'best_states_including_baseline':best,'improvements':accepted,'depths':depths,'seconds':time.monotonic()-started,'required':'Any improved count requires all symbolic primitives and exact startup; none inferred from source CFG checks.'}
    (ROOT/'pure-donor-rotations-receipt.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True)
if __name__=='__main__':main()
