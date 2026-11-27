"""Bounded independent variable permutations of six unrestricted PA logical heads.
All existing primitive positions and control edges are preserved. No theory strength claim
is inferred from source size: full-schema enumeration is a separate audited obligation.
"""
from pathlib import Path
from functools import cache
import json,itertools,time,hashlib
import baseline as e
HERE=Path(__file__).parent
BASE=HERE.parent.parent/'emitter-sharing/pa-two-rotation-2.json'
tree=e.s.tree(json.loads(BASE.read_text()));rows=e.s.sites(tree)
spans=[(503,786),(786,1085),(1085,1381),(1381,1677),(1677,1908),(1908,2258)]
perms=list(itertools.permutations('abc'));identity=perms.index(tuple('abc'))
reg={'a':5,'b':4,'c':3}
assert not any(op in('CI','CD')and v in reg.values()for op,v in e.flat(e.mac['I']))
asts=[]
for lo,hi in spans:
 a,_=e.parse(tree,lo,hi);assert len(a)==1;asts.append(a[0][0])
@cache
def rename(q,p):
 if e.s.leaf(q):
  o,v=q
  return(o,{reg[k]:reg[z]for k,z in zip('abc',perms[p])}.get(v,v))if o in('CI','CD')else q
 return rename(q[0],p),rename(q[1],p)
def subst(f,p):
 if isinstance(f,str):return dict(zip('abc',perms[p])).get(f,f)
 return f[0],subst(f[1],p),subst(f[2],p)
@cache
def size(q):return 1 if e.s.leaf(q)else size(q[0])+size(q[1])
def build(choices):
 def rec(q,at):
  end=at+size(q)
  for k,(lo,hi)in enumerate(spans):
   if lo<=at and end<=hi:return rename(q,choices[k])
  if not any(at<hi and lo<end for lo,hi in spans):return q
  assert not e.s.leaf(q)
  return rec(q[0],at),rec(q[1],at+size(q[0]))
 return rec(tree,0)
def measure(t):
 seen=set()
 def visit(q):
  if q in seen:return
  seen.add(q)
  if not e.s.leaf(q):visit(q[0]);visit(q[1])
 visit(t);return len(seen)
def audit(t,ch):
 rr=e.s.sites(t);assert [p for p,_,_ in rr]==[p for p,_,_ in rows]
 for k,(lo,hi)in enumerate(spans):
  a,_=e.parse(t,lo,hi);assert len(a)==1 and a[0][0]==subst(asts[k],ch[k])
 cfg=e.s.graph_intervals(rr);old=e.s.graph_intervals(rows)
 assert all(a[1]==b[1]for a,b in zip(cfg,old))
 for i,(r0,r1)in enumerate(zip(rows,rr)):
  if not any(lo<=i<hi for lo,hi in spans):assert r0==r1
 return len(rows)-sum(hi-lo for lo,hi in spans)
def main():
 started=time.monotonic();base=(identity,)*6;scored={base:measure(tree)};singles=[]
 for k in range(6):
  for p in range(6):
   ch=base[:k]+(p,)+base[k+1:];t=build(ch);score=measure(t);scored[ch]=score;singles.append({'head':k+1,'permutation':''.join(perms[p]),'dag':score})
 beam=[base]
 for k in range(6):
  opts=[]
  for old in beam:
   for p in range(6):
    ch=old[:k]+(p,)+old[k+1:]
    if ch not in scored:scored[ch]=measure(build(ch))
    opts.append(ch)
  beam=sorted(set(opts),key=lambda ch:(scored[ch],ch))[:16]
  print('stage',k+1,'best',scored[beam[0]],'cases',len(scored),flush=True)
 # One coordinate-refinement sweep starting from the best complete assignments.
 for round in range(2):
  opts=[]
  for old in beam[:8]:
   for k in range(6):
    for p in range(6):
     ch=old[:k]+(p,)+old[k+1:]
     if ch not in scored:scored[ch]=measure(build(ch))
     opts.append(ch)
  beam=sorted(set(beam+opts),key=lambda ch:(scored[ch],ch))[:16]
  print('refine',round+1,'best',scored[beam[0]],'cases',len(scored),flush=True)
 outputs=[]
 for rank,ch in enumerate(sorted(scored,key=lambda ch:(scored[ch],ch))[:8]):
  t=build(ch);bound=audit(t,ch);raw=e.s.compact(e.s.sites(t));name=f'pa-head-permuted-{rank}.json';(HERE/name).write_bytes(raw)
  outputs.append({'file':name,'choices':[''.join(perms[p])for p in ch],'metrics':e.s.metrics(t),'sha256':hashlib.sha256(raw).hexdigest(),'unchanged_instructions':bound,'head_asts':[subst(a,ch[i])for i,a in enumerate(asts)]})
 result={'pin':'407cdc356f6b586635e71ac92be394255f4bfea4','base_sha256':hashlib.sha256(BASE.read_bytes()).hexdigest(),'base_dag':measure(tree),'cases':len(scored),'head_spans':spans,'single_changes':singles,'best':outputs,'seconds':time.monotonic()-started,'scope':'Source AST and complete CFG checked. Independent bijective head-parameter permutations leave numerical input schedule, dominated rho8 and gated Kbundle untouched; complete-calculus enumeration is separately audited. No physicalstatecount/runtimeclaim.'}
 (HERE/'permute-heads-result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:result[k]for k in('base_dag','cases','seconds')},indent=2));print(json.dumps(outputs[:3],indent=2))
if __name__=='__main__':main()
