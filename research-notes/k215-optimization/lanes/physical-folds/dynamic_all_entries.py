"""Bounded conditional-helper alias synthesis on exact new source nodes."""
import sys,json,time,hashlib
from pathlib import Path
from functools import lru_cache
from collections import defaultdict
HERE=Path(__file__).parent;sys.path[:0]=[str(HERE.parent/'formula-encoding'),str(HERE.parent/'integration')]
import encoding_experiment as e
import allocate_bounded as base
s=e.s
oldstates=defaultdict(set)
for q,ns in e.groups.items():
 for n in ns:oldstates[n].add(q)
guards={(r['state'],s.subtree(e.tree,r['source_prefix'])):r for r in json.loads((HERE/'allocation-alias-guards.json').read_text())['rows']}

def interpret_factory(T):
 @lru_cache(None)
 def leaf(q,bit,ch,p):
  if T.get((q,bit))!=e.T.get((q,bit)):return None
  for role in e.groups.get(q,()):
   if role[bit]!=ch:continue
   guard=guards.get((q,role))
   if guard and (not any(('1'+p).endswith(g)for g in guard['required_suffix_any']) or any(T.get(tuple(k))!=e.T[tuple(k)]for k in guard['protected_detour_rows'])):continue
   if base.leaf_safe(q,bit,ch,p):return role
  return None
 @lru_cache(None)
 def f(n,p,q):
  if(q,0)not in T:return False
  for bit,ch in enumerate(n):
   if s.leaf(ch):
    if leaf(q,bit,ch,p)is None:return False
   else:
    z,_=base.edge(T,q,p,bit)
    if z is None or not f(ch,p+str(bit),z):return False
  return True
 @lru_cache(None)
 def used(n,p,q):
  assert f(n,p,q)
  ks=set()
  for bit,ch in enumerate(n):
   ks.add((q,bit))
   if s.leaf(ch):
    r=leaf(q,bit,ch,p);g=guards.get((q,r))
    if g:ks.update(tuple(k)for k in g['protected_detour_rows'])
   else:
    z,tr=base.edge(T,q,p,bit);ks.update(tr);ks.update(used(ch,p+str(bit),z))
  return frozenset(ks)
 return f,used

def run(source,name):
 st=time.monotonic();deadline=st+25
 new=s.tree(json.loads(source.read_text()));occ=defaultdict(list)
 for p,n in base.paths(new):occ[n].append(p)
 f,used=interpret_factory(e.T)
 fixed={n:{q for q in oldstates[n]if all(f(n,p,q)for p in ps)} for n,ps in occ.items()}
 fixed={n:qs for n,qs in fixed.items()if qs};states=set().union(*fixed.values())
 protected={tuple(k)for k in json.loads((HERE/'frozen_engine_rows219.json').read_text())['rows']}
 protected.discard((92,1));protected|={(81,0),(111,0),(111,1),(104,0),(128,0)}
 for n,qs in fixed.items():
  for q in qs:
   for p in occ[n]:protected|=used(n,p,q)
 qs=sorted(states)
 found=[];tried=0;pairs=0;timed=False
 for n,ps in occ.items():
  if n in fixed:continue
  for q in qs:
   keys=set()
   for p in ps:
    for bit,ch in enumerate(n):
     z,tr=base.edge(e.T,q,p,bit);keys.update(k for k in tr if k not in protected)
   if not keys:continue
   pairs+=1
   for key in keys:
    w,d,_=e.T[key]
    for target in e.groups:
     if time.monotonic()>deadline:timed=True;break
     T=dict(e.T);T[key]=(w,d,target);fn,us=interpret_factory(T);tried+=1
     if not all(fn(n,p,q)for p in ps):continue
     assert all(T[k]==e.T[k]for k in protected)
     proofrows=set().union(*(us(n,p,q)for p in ps))
     record={'source_prefix':ps[0],'state':q,'patch':list(key)+[w,d,target],'leaf_count':s.metrics(n)['leaf_occurrences'],'additional_protected_rows':[list(k)for k in sorted(proofrows-protected)]}
     found.append(record);print('FOUND',name,record['state'],record['leaf_count'],record['patch'],flush=True)
    if timed:break
   if timed:break
  if timed:break
 r={'source':str(source),'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'status':'BOUNDED_LOCAL_ALIAS_SEARCH','found':found,'pairs':pairs,'patches_tested':tried,'protected_rows':len(protected),'seconds':time.monotonic()-st,'timed_out':timed}
 (HERE/(name+'-dynamic-all-entries.json')).write_text(json.dumps(r,indent=2)+'\n');print('DONE',name,tried,len(found),r['seconds'],timed,flush=True)
if __name__=='__main__':
 run(HERE.parent/'emitter-sharing/old-nks-control-0.json','old201')
 run(HERE.parent/'emitter-sharing/combined-g-01-0.json','combined200')
