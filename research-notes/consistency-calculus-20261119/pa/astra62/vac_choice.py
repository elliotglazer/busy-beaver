from pa196_dup import here,e,sp,test_macro,compile_source,encode,verify,inc,loop
from itertools import product
from functools import lru_cache
import json,hashlib
from vac_edge_compile import compile_source
N=e.N
@lru_cache(None)
def layouts(v):
 if len(v)==1:return [v[0]]
 return [(a,b) for i in range(1,len(v)) for a in layouts(v[:i]) for b in layouts(v[i:])]
dup_forms=layouts(tuple(N["node"+str(i)] for i in (41,39,16,46,39,16)))
tail=e.tokenize(e.tree,3557,3658)
print("tail",tail)
# For the unified atom, read and consume one Cantor head from R8, select PE or PM
# by zero/positive, and clear the unused remainder of the head.
read=N["node32"]; clr=(("CD",6),("CC",1))
tag=(("CD",6),((inc(1),inc(1)),clr))
def local_run(tree,reg):
 ss=sp.sites((tree,inc(0)));end=len(ss)-1;g=sp.cfg_intervals(ss);r=reg[:];p=0
 for n in range(400000):
  if p==end:return r
  k,v,s=g[p]
  if k=="CI":r[v]+=1;p=s[0]
  elif k=="CD":
   if r[v]:r[v]-=1;p=s[1]
   else:p=s[0]
  else:p=s[0]
 raise RuntimeError("local cap")
def cn(i,j):return (i+j)*(i+j+1)//2+j
for a,b in product(range(8),range(8)):
 x=[4,31,6,2,10,7,0,0,cn(a,b)];want=x[:];want[1]+=2*(a>0);want[8]=b
 assert local_run((read,tag),x)==want
def snapshot(T,n):
 q=74;h=0;t=set()
 for _ in range(n):
  if q==254:break
  b=int(h in t);w,d,q=T[q,b]
  if w:t.add(h)
  else:t.discard(h)
  h+=d
 return q,h,t
old=snapshot(e.T,58154)
baseline=sp.sites(e.tree)
variants=[];seen=set();best=None
def attempt(d,style,group):
 atoms=[read,tag,d]
 prefix=(atoms[0],(atoms[1],atoms[2])) if not group else ((atoms[0],atoms[1]),atoms[2])
 if style=="keep-mem":
  edits={(2258,2504):None,(2584,2664):prefix}
 else:
  edits={(2340,2422):prefix,(2504,2746):None,(2338,2340):None}
 edits[tail[1][1],tail[1][2]]=None
 return sp.apply_closed_splices(e.tree,edits)
for i,d in enumerate(dup_forms):
 for style,g in product(["keep-mem","keep-eq"],range(2)):
  try:
   t=attempt(d,style,g);m=sp.metrics(t)
   if t in seen:continue
   seen.add(t)
   rec=dict(dup_shape=i,style=style,group=g,**m)
   variants.append(rec)
   if m["maximum_zero_run"]>6:continue
   rs=sp.sites(t);assert sp.cfg_arithmetic(rs)==sp.cfg_intervals(rs)
   T=compile_source(t);n=len(T)//2;rec["states"]=n
   if best is None or n<best[0]:best=n,t,T,rec
  except (ValueError,AssertionError) as ex:
   if len(variants)<2:print(str(ex)[:130])
print("eligible",len(variants),"compiled",sum("states" in z for z in variants),"best",best[3] if best else None,flush=True)
if best:
 n,t,T,rec=best;rs=sp.sites(t)
 raw=encode(T);source=sp.compact(rs)
 (here/"pa196-vac-choice.tm").write_bytes(raw);(here/"pa196-vac-choice.sites.json").write_bytes(source)
 rec["table_sha256"]=hashlib.sha256(raw).hexdigest();rec["source_sha256"]=hashlib.sha256(source).hexdigest()
 rec["primitive"]=verify(T,rs);rec["blank_same_at_58154"]=snapshot(T,58154)==old
(here/"pa196-vac-choice.json").write_text(json.dumps({"choices":len(variants),"cheapest":best[3] if best else None,"builds":variants},indent=2))

