from pathlib import Path
import sys,json,hashlib
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from frozen_context_compile import compile_source,e
from return_pop_probe import verify
rows=[]; proj=[]; starts=[]
for i,(p,o,r) in enumerate(e.rows):
    starts.append(len(rows))
    local=[('00','CD',r),('01','CB',1),('1','CB',1)] if o=='CD' and p.endswith('1') else [('',o,r)]
    for suffix,op,arg in local:
        rows.append((p+suffix,op,arg));proj.append(i)
old=e.sp.cfg_intervals(e.rows);new=e.sp.cfg_intervals(rows)
for i,(o,r,ds) in enumerate(old):
    for b,d in enumerate(ds):
        k=new[starts[i]][2][b]
        while k!=starts[proj[k]]:
            assert rows[k][1:]==('CB',1),(i,b,d,k,new[k],rows[k])
            k=new[k][2][0]
        assert proj[k]==d,(i,b,k,d)
leaves={p:(o,r) for p,o,r in rows}
def tree(p):
    return leaves[p] if p in leaves else (tree(p+'0'),tree(p+'1'))
import inspect
src=inspect.getsource(compile_source)
src=src.replace("physical=dict(T);", """leafarcs={}
    for path,op,arg in e.rows:
        q=84
        for bit in map(int,path[:-1]):
            w,d,n=T[q,bit]
            if (w,d)!=(bit,1):break
            q=n
        else:leafarcs.setdefault(((op,arg),int(path[-1])),set()).add(T[q,int(path[-1])])
    physical=dict(T);""")
src=src.replace('for b in(0,1):\n            if old_t','for b in(0,1):\n            if e.sp.leaf(t[b]) and (t[b],b) in leafarcs and (old_t is None or e.sp.leaf(old_t) or t[b]!=old_t[b]):\n                arcs.append(sorted(leafarcs[t[b],b])[pick % len(leafarcs[t[b],b])] if t[b]==("CB",1) else sorted(leafarcs[t[b],b])[0]);continue\n            if old_t')
exec(src,globals())
pick=0
for pick in range(12):
    T=compile_source(tree(''))
    checks=verify(T,rows)
    print(pick,checks['cases'],flush=True)
    if checks['status']=='PASS':break
raw=''.join(f'{q} {b} {w} {"R" if d==1 else "L"} {z}\n' for (q,b),(w,d,z) in sorted(T.items())).encode()
(here/'pa184-even-cd.native.tm').write_bytes(raw)
result=dict(states=len(T)//2,source=len(rows),table_sha256=hashlib.sha256(raw).hexdigest(),sites=[i for i,(p,o,r) in enumerate(e.rows) if o=='CD' and p.endswith('1')],checks=verify(T,rows),cfg='every original branch contracts exactly',six_zeros=sum('000000' in p for p,o,r in rows))
(here/'pa184-even-cd.json').write_text(json.dumps(result,indent=2))
print(result)


