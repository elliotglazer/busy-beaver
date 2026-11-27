"""Bounded exact-word Q binary-source layout beam. No table synthesis."""
from pathlib import Path
from functools import lru_cache
from collections import defaultdict
import sys,json,time,hashlib,datetime,argparse
ap=argparse.ArgumentParser(description='Bounded same-word full-FOL source layout probe; no allocation or formula edits.')
ap.add_argument('--source',type=Path,required=True)
ap.add_argument('--source-sha256',required=True)
ap.add_argument('--emitter-start',type=int,required=True)
ap.add_argument('--emitter-end',type=int,required=True)
ap.add_argument('--output',type=Path,required=True)
ap.add_argument('--label',default='full-fol')
args=ap.parse_args()
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent.parent;O=args.output;O.mkdir(exist_ok=False)
sys.path[:0]=[str(L/'formula-encoding/pa196-backend'),str(L/'physical-folds')]
import baseline as pa
from ci1_tail_guard import ci1_bad_sites
s=pa.s
SOURCE=args.source;TABLE=L/'formula-encoding/pa196-backend/upstream/PA196/Table.lean'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==args.source_sha256
assert 0<=args.emitter_start<args.emitter_end
rows=json.loads(SOURCE.read_text());tree=s.tree(rows);T=dict(pa.T);groups,oldpaths=pa.b.decoder_map(pa.T,pa.tree)
N=[];intern={};HSH=[];CAP=80000
class Budget(Exception):pass
def node(x):
 if x not in intern:
  if len(N)>=CAP:raise Budget()
  intern[x]=len(N);N.append(x);HSH.append(hashlib.sha256(repr(x).encode() if isinstance(x[0],str) else b'N'+HSH[x[0]]+HSH[x[1]]).digest())
 return intern[x]
def cv(t):return node(t if s.leaf(t) else tuple(cv(ch)for ch in t))
def leaf(q):return isinstance(N[q][0],str)
original_root=cv(pa.tree);root=cv(tree)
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
def mutable(q):
 inside=set();outside=set()
 def visit(n,start):
  end=start+bounds(n)[2]
  if args.emitter_start<=start and end<=args.emitter_end:inside.add(n)
  else:outside.add(n)
  if not leaf(n):
   a,b=N[n];visit(a,start);visit(b,start+bounds(a)[2])
 visit(q,0)
 return inside-outside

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
 def go(q):return new if q==old else q if leaf(q) else node(tuple(go(ch)for ch in N[q]))
 return go(root)
def expand(q,p=''):
 if leaf(q):return [[p,*N[q]]]
 return expand(N[q][0],p+'0')+expand(N[q][1],p+'1')
rawguards=json.loads((L/'physical-folds/pa196-complete-entry-guards.json').read_text())['rows']
G={(r['state'],s.subtree(pa.tree,r['source_prefix'])):r for r in rawguards}
roleinfo=[];oldunion=defaultdict(int);aliases={q for q,ns in groups.items()if len(ns)>1}
for q,ns in groups.items():
 for n in ns:
  g=G.get((q,n));mask=sum(1<<k for k in range(128)if g is None or any(format(k,'07b').endswith(x)for x in g['required_suffix_any']))
  nid=cv(n);oldunion[nid]|=mask
  if q in aliases:roleinfo.append((q,nid,mask))
# Shift a bitset of possible seven-bit path suffixes; only masks observed are cached.
@lru_cache(None)
def shift(mask,bit):
 out=0
 while mask:
  bitpos=(mask&-mask).bit_length()-1;out|=1<<(((bitpos<<1)|bit)&127);mask&=mask-1
 return out
base_nodes=set(reachable(root));basecount=len(base_nodes)
def score(q):
 reach=reachable(q);b=bounds(q)
 if len(reach)>basecount+2 or b[1]>6 or b[3]>54:return None
 ctx={q:1<<1}
 for n in sorted(reach,reverse=True):
  if leaf(n):continue
  m=ctx.get(n,0)
  for bit,ch in enumerate(N[n]):ctx[ch]=ctx.get(ch,0)|shift(m,bit)
 for n in reach:
  if N[n]==('CI',1) and ctx.get(n,0)&((1<<0)|(1<<64)):return None
 uses=defaultdict(int)
 for state,n,mask in roleinfo:
  if ctx.get(n,0)&mask:uses[state]+=1
 retained=sum(max(0,k-1)for k in uses.values());uncovered=sum(bool(ctx.get(n,0)&~mask)for n,mask in oldunion.items()if n in reach)
 return(len(reach)-retained+uncovered,len(reach),-retained,uncovered,len(reach-base_nodes),b[3])
def main():
 global N,intern,HSH
 begun=time.monotonic();deadline=begun+15;baseline=score(root);beam=[root];visited={HSH[root]};hist={root:[]};evaluated=0;levels=[];best={};budget=False;peak=len(N)
 try:
  for depth in range(1,17):
   cand={}
   for parent in beam:
    for q in sorted(mutable(parent)):
     for dr,new in rotations(q):
      if time.monotonic()>deadline:raise Budget()
      rr=replace(parent,q,new);evaluated+=1
      if HSH[rr]in visited:continue
      visited.add(HSH[rr]);sc=score(rr)
      if sc is None:continue
      cand[rr]=sc;hist[rr]=hist[parent]+[{'node_sha256':HSH[q].hex(),'direction':dr,'scope':'all_occurrences'}]
      if sc[1]<basecount or sc[:4]<baseline[:4]:best[rr]=sc
   if not cand:break
   ordered=sorted(cand,key=lambda r:(cand[r],HSH[r]));plateau=[r for r in ordered if cand[r][1]>=basecount+1];diverse=sorted(cand,key=lambda r:HSH[r])
   beam=list(dict.fromkeys(ordered[:8]+plateau[:4]+diverse[:4]))[:16]
   levels.append({'depth':depth,'valid':len(cand),'best':cand[ordered[0]],'beam':len(beam)});print('level',json.dumps(levels[-1]),flush=True)
   peak=max(peak,len(N));best=dict(sorted(best.items(),key=lambda kv:(kv[1],HSH[kv[0]]))[:8])
   keep=list(dict.fromkeys(beam+list(best)));oldN=N;oldhist=hist;oldbest=best
   N=[];intern={};HSH=[];boundary.cache_clear();bounds.cache_clear();assert cv(pa.tree)==original_root;assert cv(tree)==root
   @lru_cache(None)
   def remap(q):
    x=oldN[q];return node(x if isinstance(x[0],str)else tuple(remap(ch)for ch in x))
   mapping={q:remap(q)for q in keep};beam=[mapping[q]for q in beam];best={mapping[q]:sc for q,sc in oldbest.items()};hist={mapping[q]:oldhist[q]for q in keep}
 except Budget:budget=True
 saved=[]
 for i,q in enumerate(sorted(best,key=lambda r:(best[r],HSH[r]))[:2]):
  rr=expand(q);assert [r[1:]for r in rr]==[r[1:]for r in rows]
  assert s.graph_intervals(rr)==s.graph_arithmetic(rr)[0]==s.graph_intervals(rows)
  assert not ci1_bad_sites(rr)
  assert rr[:args.emitter_start]==rows[:args.emitter_start] and rr[args.emitter_end:]==rows[args.emitter_end:]
  raw=s.compact(rr);file=O/f'layout-{i}.sites.json';file.write_bytes(raw)
  saved.append({'path':str(file),'sha256':hashlib.sha256(raw).hexdigest(),'score':best[q],'metrics':s.metrics(s.tree(rr)),'moves':hist[q]})
 result={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'baseline_source_sha256':hashlib.sha256(SOURCE.read_bytes()).hexdigest(),'baseline_table_sha256':hashlib.sha256(TABLE.read_bytes()).hexdigest(),'label':args.label,'emitter_span':[args.emitter_start,args.emitter_end],'time_cap_seconds':15,'interned_node_cap':80000,'baseline_score':baseline,'seconds':time.monotonic()-begun,'evaluated':evaluated,'visited':len(visited),'budget_stop':budget,'peak_interned_nodes':peak,'levels':levels,'saved':saved,'scope':'Exact-word, two-CFG and canonicalCI1 checks. Alias-retention score is heuristic, no physical state claim.'}
 (O/'layout-result.json').write_text(json.dumps(result,indent=2)+'\n');print('RESULT',json.dumps({k:v for k,v in result.items()if k not in('levels','saved')}),'saved',len(saved),flush=True)
if __name__=='__main__':main()




