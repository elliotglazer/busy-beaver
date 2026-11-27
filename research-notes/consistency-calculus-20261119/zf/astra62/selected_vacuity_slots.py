from pathlib import Path
import json,hashlib
here=Path(__file__).resolve().parent
exec((here/'full_h2_dup_price.py').read_text().split('records=[]')[0])
shared=(here.parent.parent/'pa/astra62/vac_choice.py').read_text()
env=dict(N=e.N,inc=lambda i:('CI',i),sp=sp,product=itertools.product)
exec(shared[shared.index('read=N'):shared.index('def snapshot')],env)
read,tag=env['read'],env['tag']
best=None; scores=[];bad={}
def separate(t,edits):
    base_sites=s.sites(t)
    replacements={}
    def cover(node,p,lo,hi,a,b,repl):
        if hi<=a or lo>=b:return
        if a<=lo and hi<=b:
            replacements[p]=repl if lo==a and repl is not None else (('CD',6),('CC',1))
            return
        mid=lo+sp.size(node[0])
        cover(node[0],p+'0',lo,mid,a,b,repl)
        cover(node[1],p+'1',mid,hi,a,b,repl)
    for (a,b),val in edits.items():cover(t,'',0,len(base_sites),a,b,val)
    def patch(node,p):
        if p in replacements:return replacements[p]
        if s.leaf(node):return node
        return tuple(patch(c,p+str(b)) for b,c in enumerate(node))
    def pc(p):return next(j for j,row in enumerate(base_sites) if row[0].startswith(p))
    spans=sorted((pc(p),pc(p)+sum(x[0].startswith(p) for x in base_sites),sp.size(new)) for p,new in replacements.items())
    return patch(t,''),spans
for i,t in enumerate(layouts(atoms)):
 for sty in ('mem','eq'):
  for g in (0,1):
   prefix=((read,tag),t) if g else (read,(tag,t))
   edits={(2258,2504):None,(2584,2664):prefix} if sty=='mem' else {(2340,2422):prefix,(2504,2746):None,(2338,2340):None}
   edits[bind[301]]=None
   new,spans=separate(tree,edits)
   try:n,T,live=price(new)
   except (ValueError,KeyError) as ex:bad[str(ex)]=bad.get(str(ex),0)+1;continue
   scores.append((n,i,sty,g))
   if best is None or n<best[0]:best=n,i,sty,g,new,T,live,spans
n,i,sty,g,new,T,live,spans=best
sites=s.sites(new);baseline=s.sites(tree)
cfg=sp.cfg_intervals(sites);assert cfg==sp.cfg_arithmetic(sites)
ed=spans
def rel(j):return j+sum(z-b+a for a,b,z in ed if j>=b)
checked=0
for j,(op,arg,dest) in enumerate(sp.cfg_intervals(baseline)):
 if any(a<=j<b for a,b,z in ed):continue
 assert all(not any(a<k<b for a,b,z in ed) for k in dest)
 assert cfg[rel(j)]==(op,arg,tuple(map(rel,dest))),(j,cfg[rel(j)],op,arg,dest)
 checked+=1
ids={q:j for j,q in enumerate(sorted(live))};ids[209]=n
stem='selected-vacuity-slots'
blob=''.join(f'{ids[q]} {b} {w} {"R" if d==1 else "L"} {ids[z]}\n' for (q,b),(w,d,z) in sorted(T.items()) if q in live).encode()
src=s.compact(sites)
(here/(stem+'.tm')).write_bytes(blob)
(here/(stem+'.sites.json')).write_bytes(src)
def h(x):return hashlib.sha256(x).hexdigest()
meta=dict(native_to_dense=ids,decoder_entry=ids[74],states=n,source_sha256=h(src),sha256=h(blob),sites=len(sites),retained_cfg=checked,edits=ed,best=[n,i,sty,g],scores=scores,errors=bad)
(here/(stem+'-receipt.json')).write_text(json.dumps(meta))
print(n,len(sites),checked,ed,bad,flush=True)
from native_physical import check
check(stem)


