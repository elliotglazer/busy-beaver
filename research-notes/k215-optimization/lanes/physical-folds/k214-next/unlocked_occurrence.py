"""Bounded closed-rotation beam, retaining context-sharing in the score."""
from pathlib import Path
from functools import lru_cache
from collections import defaultdict, Counter
import sys,json,time,hashlib,itertools
P=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/emitter-sharing'); OWN=Path(__file__).parent;sys.dont_write_bytecode=True;sys.path[:0]=[str(P.parent/'emitter-sharing'),str(P.parent/'formula-encoding/pa196-backend')]
import source_language as s
import baseline as pa
OLD_SOURCE=P.parent/'formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json'
SOURCE=OWN/'witness-identity.sites.json'
TABLE=P.parent/'emitter-sharing/unfold1305-214/candidate.native.tm'
rows=json.loads(SOURCE.read_text());tree=s.tree(rows);T=pa.b.read_table(TABLE.read_bytes().replace(b'#! start 74\n',b'#! start 0\n',1));oldtree=s.tree(json.loads(OLD_SOURCE.read_text()));groups,oldpaths=pa.b.decoder_map(T,oldtree)
N=[];intern={};H=[];CAP=120000
class Budget(Exception):pass
def node(x):
 if x not in intern:
  if len(N)>=CAP:raise Budget()
  intern[x]=len(N);N.append(x)
  payload=repr(x).encode() if isinstance(x[0],str) else b"N"+H[x[0]]+H[x[1]]
  H.append(hashlib.sha256(payload).digest())
 return intern[x]
def cv(t):return node(t if s.leaf(t) else tuple(cv(ch)for ch in t))
def leaf(q):return isinstance(N[q][0],str)
base_root=cv(oldtree);root=cv(tree)
anchor=cv(next(iter(groups[1329])))
locked={cv(n) for n in pa.sp.nodes(next(iter(groups[1329])))}
@lru_cache(None)
def boundary(q):
 if leaf(q):
  op,a=N[q];return (1,0,False)if op=='CD' else(a,0,False)if op=='CB' else(0,a,False)if op=='CC' else(0,0,op=='CH')
 a,b=map(boundary,N[q]);return max(a[0]-1,b[0],0),max(a[1],b[1]-1,0),a[2]or b[2]
@lru_cache(None)
def bounds(q):
 if leaf(q):return 0,0,1,0
 a,b=map(bounds,N[q]);lead=1+a[0];return lead,max(lead,a[1],b[1]),a[2]+b[2],1+max(a[3],b[3])
def reachable(q):
 seen=set();todo=[q]
 while todo:
  q=todo.pop()
  if q in seen:continue
  seen.add(q)
  if not leaf(q):todo.extend(N[q])
 return seen
def rotations(q):
 if leaf(q):return []
 a,b=N[q];out=[]
 if not leaf(b):
  c,d=N[b]
  if all(boundary(x)==(0,0,False)for x in(a,c,d)):out.append(('L',node((node((a,c)),d))))
 if not leaf(a):
  c,d=N[a]
  if all(boundary(x)==(0,0,False)for x in(c,d,b)):out.append(('R',node((c,node((d,b))))))
 return out
def replace(root,old,new):
 @lru_cache(None)
 def go(q):
  if q==old:return new
  return q if leaf(q)else node(tuple(go(ch)for ch in N[q]))
 return go(root)
def occurrences(q,p=''):
 if leaf(q):return
 yield p,q
 for bit,ch in enumerate(N[q]):yield from occurrences(ch,p+str(bit))
def replace_at(q,path,new):
 if not path:return new
 bit=int(path[0]);children=list(N[q]);children[bit]=replace_at(children[bit],path[1:],new)
 return node(tuple(children))
def expand(q,p=''):
 if leaf(q):return [[p,*N[q]]]
 return expand(N[q][0],p+'0')+expand(N[q][1],p+'1')
# Suffix masks are enough for all remaining alias guards. Keep singleton
# guard coverage in the score so moving an old node into a bad context costs.
rawguards=json.loads((P.parent/'physical-folds/pa196-complete-entry-guards.json').read_text())['rows'];G={(r['state'],s.subtree(pa.tree,r['source_prefix'])):r for r in rawguards}
roleinfo=[];oldunion=defaultdict(int);aliases={q for q,ns in groups.items()if len(ns)>1}
for q,ns in groups.items():
 for n in ns:
  r=G.get((q,n)) if q not in(1305,1339,1355) else None
  mask=sum(1<<k for k in range(8)if r is None or any(format(k,'03b').endswith(g)for g in r['required_suffix_any']))
  nid=cv(n);oldunion[nid]|=mask
  if q in aliases:roleinfo.append((q,nid,mask))
SHIFT=[[sum(1<<(((k<<1)|bit)&7)for k in range(8)if mask>>k&1)for mask in range(256)]for bit in(0,1)]
# Repeated transitions collapse bits, so use set union rather than arithmetic sum.
SHIFT=[[sum({1<<(((k<<1)|bit)&7)for k in range(8)if mask>>k&1})for mask in range(256)]for bit in(0,1)]
@lru_cache(None)
def ci_safe(q,trail):
 if leaf(q):return True
 for bit,ch in enumerate(N[q]):
  if leaf(ch):
   if N[ch]==('CI',1) and bit==0 and trail>=5:return False
  elif not ci_safe(ch,min(5,trail+1) if bit==0 else 0):return False
 return True

def score(q):
 reach=reachable(q);b=bounds(q)
 if not ci_safe(q,0):return None
 if len(reach)>199 or b[1]>6 or b[3]>38:return None
 ctx={q:1<<1}
 for n in sorted(reach,reverse=True):
  if leaf(n):continue
  m=ctx.get(n,0)
  for bit,ch in enumerate(N[n]):ctx[ch]=ctx.get(ch,0)|SHIFT[bit][m]
 uses=defaultdict(int)
 for state,n,mask in roleinfo:
  if ctx.get(n,0)&mask:uses[state]+=1
 retained=sum(max(0,k-1)for k in uses.values());uncovered=sum(bool(ctx.get(n,0)&~mask)for n,mask in oldunion.items()if n in reach)
 return (len(reach)-retained+uncovered,len(reach),-retained,uncovered,b[3])
def main():
 global N,intern,H
 start=time.monotonic();deadline=start+35;baseline=score(base_root);beam=[base_root,root];visited={H[base_root],H[root]};hist={base_root:[],root:[]};evaluated=0;levels=[];promising={};budget=False;peak_nodes=len(N)
 try:
  for depth in range(1,13):
   candidates={};generated=0
   for parent in beam:
    occ=list(occurrences(parent));counts=Counter(q for _,q in occ)
    for path,q in occ:
     if False:continue
     for dr,new in rotations(q):
      if time.monotonic()>deadline:raise Budget()
      n_before=len(N)
      rr=replace_at(parent,path,new);evaluated+=1
      if H[rr] in visited:
       for xx in N[n_before:]:del intern[xx]
       del N[n_before:];del H[n_before:];boundary.cache_clear();bounds.cache_clear();ci_safe.cache_clear()
       continue
      visited.add(H[rr]);sc=score(rr)
      if sc is None:
       for xx in N[n_before:]:del intern[xx]
       del N[n_before:];del H[n_before:];boundary.cache_clear();bounds.cache_clear();ci_safe.cache_clear()
       continue
      generated+=1;candidates[rr]=sc;hist[rr]=hist[parent]+[{'node_sha256':H[q].hex(),'direction':dr,'scope':'one_occurrence','source_path':path}]
      if sc[0]<baseline[0]:promising[rr]=sc
   if not candidates:break
   ordered=sorted(candidates,key=lambda r:(candidates[r],H[r]));plateau=[r for r in ordered if candidates[r][1]>=197];diverse=sorted(candidates,key=lambda r:H[r])
   chosen=[]
   for r in ordered[:8]+plateau[:4]+diverse[:4]:
    if r not in chosen:chosen.append(r)
   beam=chosen[:16];levels.append({'depth':depth,'generated_valid':generated,'best':list(candidates[ordered[0]]),'beam':len(beam),'interned_nodes':len(N)})
   pass # compact output only
   peak_nodes=max(peak_nodes,len(N))
   promising=dict(sorted(promising.items(),key=lambda kv:(kv[1],H[kv[0]]))[:8])
   keep=list(dict.fromkeys(beam+list(promising)))
   oldN=N;oldH=H;oldhist=hist;oldpromising=promising
   N=[];intern={};H=[];boundary.cache_clear();bounds.cache_clear();ci_safe.cache_clear()
   cv(oldtree);base_again=cv(tree);assert base_again==root
   @lru_cache(None)
   def remap(q):
    x=oldN[q]
    return node(x if isinstance(x[0],str) else tuple(remap(ch)for ch in x))
   mapping={q:remap(q)for q in keep}
   beam=[mapping[q]for q in beam]
   promising={mapping[q]:sc for q,sc in oldpromising.items()}
   hist={mapping[q]:oldhist[q]for q in keep}
 except Budget:budget=True
 saved=[];out=OWN/'unlocked-occurrence';out.mkdir(exist_ok=True)
 for i,q in enumerate(sorted(promising,key=lambda r:(promising[r],r))[:2]):
  rr=expand(q);assert [r[1:]for r in rr]==[r[1:]for r in rows]
  assert s.graph_intervals(rr)==s.graph_arithmetic(rr)[0]==s.graph_intervals(rows)
  data=s.compact(rr);name=f'beam-promising-{i}.json';(out/name).write_bytes(data);saved.append({'file':name,'sha256':hashlib.sha256(data).hexdigest(),'score':list(promising[q]),'metrics':s.metrics(s.tree(rr)),'moves':hist[q]})
 result={'scope':'One-occurrence closed-factor rotations, starting with a multiply used subtree. No1329 anchor restriction; original and alternative214 layouts are seeds. CI1 tail guard and exact primitive word/two CFG checks. Heuristic source score only; no table emitted.','source_sha256':hashlib.sha256(SOURCE.read_bytes()).hexdigest(),'baseline_score':list(baseline),'seconds':time.monotonic()-start,'budget_stop':budget,'evaluated':evaluated,'visited':len(visited),'interned_nodes':len(N),'peak_interned_nodes':peak_nodes,'levels':levels,'promising_sources':saved}
 (out/'beam-result.json').write_text(json.dumps(result,indent=2)+'\n');print('RESULT',json.dumps({k:v for k,v in result.items()if k not in('levels','promising_sources')}),'saved',len(saved),flush=True)
if __name__=='__main__':main()



