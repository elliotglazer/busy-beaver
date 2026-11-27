"""Eight independent bundle-factor parameter swaps, preserving source tree shape."""
from pathlib import Path
from functools import cache
from collections import Counter,defaultdict
import sys,json,itertools,hashlib,time
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'pa196-backend'))
import baseline as e,compile_k as k
s=e.s
BASE=HERE/'pa196-backend/pa-round2-0-0-h5swap.json'
EXPECTED='cb95a219e1f4fd9fbd620fd1667312ef31975c24457adf23a01c45fa86aee8bb'
assert hashlib.sha256(BASE.read_bytes()).hexdigest()==EXPECTED
tree=s.tree(json.loads(BASE.read_text()));rows=s.sites(tree)
I,Q,R,E,N=e.I,e.Q,e.R,e.E,e.Nn
forms=[I(E('a','b'),Q('c',E('a','b'))),I(R('a','b'),Q('c',R('a','b'))),k.safe('a','b','c')]
_,nodes=e.parse(tree,2258,4209)
spans=[]
for f in forms:
 matches=[(a,b) for g,a,b in nodes if f==g];assert len(matches)==1,matches
 spans.append(matches[0])
@cache
def size(q):return 1 if s.leaf(q) else size(q[0])+size(q[1])
@cache
def ren(q):
 if s.leaf(q):return(q[0],{4:5,5:4}.get(q[1],q[1])) if q[0] in ('CI','CD') else q
 return ren(q[0]),ren(q[1])
def subst(f):
 if isinstance(f,str):return {'a':'b','b':'a'}.get(f,f)
 return f[0],subst(f[1]),subst(f[2])
def build(ch):
 def rec(q,at):
  en=at+size(q)
  for i,(a,b) in enumerate(spans):
   if a<=at and en<=b:return ren(q) if ch[i] else q
  if not any(at<b and a<en for a,b in spans):return q
  assert not s.leaf(q)
  return rec(q[0],at),rec(q[1],at+size(q[0]))
 return rec(tree,0)
# Count source-node ownership from complete occurrences. The owner is the smallest listed region.
regions=[('prefix',0,503),('head1',503,786),('head2',786,1085),('head3',1085,1381),('head4',1381,1677),('head5',1677,1908),('head6',1908,2258)]+[(n,*ab) for n,ab in zip(('Delta','V','K'),spans)]+[('tail',4209,len(rows))]
owners=defaultdict(set);occs=Counter();first={}
def walk(q,at):
 en=at+size(q);own=next((name for name,a,b in regions if a<=at and en<=b),'cross_boundary')
 owners[q].add(own);occs[q]+=1;first.setdefault(q,at)
 if not s.leaf(q):walk(q[0],at);walk(q[1],at+size(q[0]))
walk(tree,0)
exclusive=Counter(next(iter(v)) for q,v in owners.items() if len(v)==1)
high=[{'first':first[q],'length':size(q),'occurrences':occs[q],'owners':sorted(owners[q]),'node_hash':hashlib.sha256(repr(q).encode()).hexdigest()} for q in owners if not s.leaf(q) and len(owners[q])==1 and occs[q]==1]
high.sort(key=lambda x:-x['length'])
results=[];trees={};oldg=s.graph_intervals(rows)
for ch in itertools.product((0,1),repeat=3):
 t=build(ch);rr=s.sites(t);g=s.graph_intervals(rr)
 assert [x[0] for x in rr]==[x[0] for x in rows]
 assert all(a[1]==b[1] for a,b in zip(g,oldg))
 assert g==s.graph_arithmetic(rr)[0]
 for i,(a,b) in enumerate(spans):
  ff,_=e.parse(t,a,b);assert len(ff)==1 and ff[0][0]==(subst(forms[i]) if ch[i] else forms[i])
 assert all(rr[i]==rows[i] for i in range(len(rows)) if not any(a<=i<b for a,b in spans))
 raw=s.compact(rr);r={'swaps':ch,'metrics':s.metrics(t),'sha256':hashlib.sha256(raw).hexdigest()}
 results.append(r);trees[ch]=t;print(json.dumps(r),flush=True)
for r in sorted(results,key=lambda x:(x['metrics']['dag_nodes'],x['swaps']))[:3]:
 if any(r['swaps']):
  name='bundle-swaps-'+''.join(map(str,r['swaps']))+'.sites.json';(HERE/name).write_bytes(s.compact(s.sites(trees[tuple(r['swaps'])])));r['file']=name
out={'baseline_sha256':EXPECTED,'baseline_metrics':s.metrics(tree),'factor_spans':spans,'exclusive_nodes_by_region':dict(exclusive),'unique_occurrence_high_nodes':high[:24],'results':results,'scope':'Source AST, register-renaming and complete control-flow checked. Original c!=a,b guard, rho8, parameter reads, stack count and startup tree shape unchanged. Full axiom-family equivalence requires two-instance projection/recombination. No new machine allocation or kernel proof.'}
(HERE/'bundle-swap-result.json').write_text(json.dumps(out,indent=2)+'\n')
print('exclusive',dict(exclusive));print('spans',spans)
