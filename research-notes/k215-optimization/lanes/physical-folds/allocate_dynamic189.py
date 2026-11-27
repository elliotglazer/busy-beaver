#!/usr/bin/env python3
"""Bounded own row-protected allocator. Synthesis/prefix evidence, not runtime proof.
Derived from the source-read allocate219.py/model and exact decoder prefix interpreter.
The old engine classification is an inherited synthesis filter, not current verification.
"""
from pathlib import Path
from collections import defaultdict,Counter
from functools import lru_cache
from types import SimpleNamespace
import argparse,json,hashlib,time
import sys
sys.path[:0]=[str(Path(__file__).resolve().parents[1]/"emitter-sharing"),str(Path(__file__).resolve().parents[1]/"formula-encoding"/"upstream"/"candidate-k215"/"code")]
import source_language as s
import source_splice as sp
import build221 as b
K=Path(r'C:\Users\glaze\Documents\Codex\2026-10-20\k230-pa-mm0\work\pa-mm0\reference\k215\upstream')
ENGINE=Path(__file__).resolve().parents[1]/'physical-folds'/'frozen_engine_rows219.json'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def paths(n,p=''):
 if s.leaf(n):return
 yield p,n
 yield from paths(n[0],p+'0');yield from paths(n[1],p+'1')
def edge(T,q,p,bit):
 tape={-1:1,**{i:int(v)for i,v in enumerate(p+str(bit))}};before=dict(tape);h=len(p);used=[]
 for _ in range(100):
  if h==len(p)+1:return (q if tape==before else None),used
  if h not in tape or(q,tape[h])not in T:return None,used
  k=(q,tape[h]);used.append(k);w,d,q=T[k];tape[h]=w;h+=d
 return None,used

def leaf_safe(q,bit,ch,prefix):
 # Sufficient all-tape local-entry conditions from physical-folds/leaf-entry-blocks.json.
 suffixes={(72,1,('CC',2)):'1',(122,0,('CD',1)):'1',(122,0,('CD',5)):'0',
           (138,1,('CC',2)):'11',(150,1,('CI',1)):'1',(152,1,('CI',1)):'0'}
 if (q,bit,ch) in suffixes and not ('1'+prefix).endswith(suffixes[q,bit,ch]):return False
 if q==108 and bit==1:
  required={'CC':'101','CB':'001'}.get(ch[0])
  if required is not None and not ('1'+prefix+'1').endswith(required):return False
 return True

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--source',type=Path,required=True);ap.add_argument('--output',type=Path,required=True);ap.add_argument('--limit',type=int,default=30);ap.add_argument('--fresh',type=int,default=0);ap.add_argument('--relax',type=int,default=0);ap.add_argument('--patch189',type=int,choices=[0,129,178],default=0);a=ap.parse_args()
 a.output.mkdir(parents=True,exist_ok=False)
 table=K/'k215.native.tm'
 src=K/'sites215.json'
 T=b.read_table(table.read_bytes());old=s.tree(json.loads(src.read_text()));new=s.tree(json.loads(a.source.read_text()))
 assert sha(table)=='9683d6ed9628e6ce407c315b08f5da3d063da94e92706f275ca0f33e8272e4b2'
 assert sha(src)=='17af207195179b2508bf91154cd00739374f8862207ca21b9a3cb9098aa6f5ba'
 original=dict(T);assert T[81,0]==(0,-1,111)
 assert [T[k]for k in[(111,0),(111,1),(104,0),(128,0)]]==[(0,1,104),(1,1,128),(0,1,123),(0,1,21)]
 groups,oldpaths=b.decoder_map(T,old);oldstates=defaultdict(set)
 for q,ns in groups.items():
  for n in ns:oldstates[n].add(q)
 guard_path=ENGINE.with_name('allocation-alias-guards.json')
 guards={}
 for row in json.loads(guard_path.read_text())['rows']:
  role=s.subtree(old,row['source_prefix'])
  assert hashlib.sha256(s.compact(s.sites(role))).hexdigest()==row['role_sha256']
  assert role in groups[row['state']]
  guards[row['state'],role]=row
 if a.patch189:
  T[156,0]=(0,1,a.patch189)
 occ=defaultdict(list)
 for p,n in paths(new):occ[n].append(p)
 @lru_cache(None)
 def compatible(n,p,q):
  if q not in oldstates.get(n,()):return False
  guard=guards.get((q,n))
  if guard is not None and not any(('1'+p).endswith(g)for g in guard['required_suffix_any']):return False
  for bit,ch in enumerate(n):
   if s.leaf(ch):
    if not leaf_safe(q,bit,ch,p):return False
    continue
   z,_=edge(T,q,p,bit)
   if z is None or not compatible(ch,p+str(bit),z):return False
  return True
 # Discover entire immutable decoder interpretations, including previously
 # unobserved contextual roles. Leaf witnesses use an exact old entry and guard.
 @lru_cache(None)
 def leaf_witness(q,bit,ch,p):
  if T.get((q,bit))!=original.get((q,bit)):return None
  for role in groups.get(q,()):
   if role[bit]!=ch:continue
   guard=guards.get((q,role))
   if guard is not None and not any(('1'+p).endswith(g)for g in guard['required_suffix_any']):continue
   if guard and any(T.get(tuple(k))!=original.get(tuple(k))for k in guard['protected_detour_rows']):continue
   if leaf_safe(q,bit,ch,p):return role
  return None
 @lru_cache(None)
 def immutable(n,p,q):
  if (q,0)not in T:return False
  for bit,ch in enumerate(n):
   if s.leaf(ch):
    if leaf_witness(q,bit,ch,p)is None:return False
   else:
    z,_=edge(T,q,p,bit)
    if z is None or not immutable(ch,p+str(bit),z):return False
  return True
 @lru_cache(None)
 def footprint(n,p,q):
  assert immutable(n,p,q)
  rows=set()
  for bit,ch in enumerate(n):
   rows.add((q,bit))
   if s.leaf(ch):
    role=leaf_witness(q,bit,ch,p);guard=guards.get((q,role))
    if guard:rows.update(tuple(k)for k in guard['protected_detour_rows'])
   else:
    z,trace=edge(T,q,p,bit);rows.update(trace);rows.update(footprint(ch,p+str(bit),z))
  return frozenset(rows)
 fixed={};incompatible=[]
 for n,ps in occ.items():
  options={q for q in oldstates.get(n,())if all(compatible(n,p,q)for p in ps)}
  if options:fixed[n]=options
  elif n in oldstates:incompatible.append({'path':ps[0],'size':sp.size(n),'states':sorted(oldstates[n])})
 # Existing candidates retain their original all-occurrence proof. Seek
 # additional aliases only for roles which otherwise require a new state.
 immutable_aliases=[]
 for n,ps in occ.items():
  if n in fixed:continue
  options={q for q,bit in T if bit==0 and all(immutable(n,p,q)for p in ps)}
  if options:
   fixed[n]=options
   immutable_aliases.append({'path':ps[0],'states':sorted(options),'size':sp.size(n)})
 fixed_all={n:set(qs)for n,qs in fixed.items()}
 # Select one immutable entry for each fixed role. Its complete execution
 # footprint is protected, including any unselected alternatives actually used.
 frequency=Counter(q for qs in fixed.values()for q in qs)
 selected=set();fixed_alternatives=[]
 for n in sorted(fixed,key=lambda n:(len(fixed[n]),-sp.size(n))):
  qs=fixed[n]
  q=min(qs,key=lambda q:(q not in selected,-frequency[q],q))
  if len(qs)>1:fixed_alternatives.append({'path':occ[n][0],'options':sorted(qs),'selected':q})
  fixed[n]={q};selected.add(q)
 relaxed=[]
 if a.relax:
  for n in list(fixed):
   if sp.size(n)<=a.relax and all(len(groups[q])==1 and q!=84 for q in fixed[n]):
    relaxed.append(n);del fixed[n]
 newnodes=[n for n in occ if n not in fixed]
 used=set().union(*fixed.values()) if fixed else set()
 pool=sorted({q for q,bit in T}-used)+list(range(500,500+a.fresh))
 protected={tuple(k)for k in json.loads(ENGINE.read_text())['rows']if tuple(k)in T}
 protected.discard((92,1));protected|={(81,0),(111,0),(111,1),(104,0),(128,0)}
 # Protect intermediate rows used by each retained old contextual decoder role.
 helper=set()
 for n,qs in fixed.items():
  for p in occ[n]:
   for q in qs:
    helper.update(footprint(n,p,q))
    for bit,ch in enumerate(n):
     if s.leaf(ch):continue
     z,trace=edge(T,q,p,bit);assert z is not None
     helper.update(trace[1:])
 protected|=helper
 leafacts=defaultdict(Counter)
 for q,ns in groups.items():
  for n in ns:
   for bit,ch in enumerate(n):
    if s.leaf(ch):leafacts[ch,bit][T[q,bit]]+=1
 defaults={}
 for key,acts in leafacts.items():
  direct=[act for act in acts if act[:2]==(key[1],1)]
  defaults[key]=max(direct or acts,key=lambda act:acts[act])
 # Known unchanged canonical return entries from accepted runtime.
 for op,arg,q in [('CC',1,1),('CC',2,16),('CB',1,302)]:
  key=((op,arg),1)
  if key in leafacts:defaults[key]=(0,-1,q);leafacts[key][defaults[key]]+=1
 domains={n:set(pool)for n in newnodes};reqs={}
 if new in domains:domains[new]&={84}
 else:assert fixed[new]=={84}
 for n in newnodes:
  for q in list(domains[n]):
   valid=True;req=[]
   for bit,ch in enumerate(n):
    if(q,bit)not in protected:continue
    act=T[q,bit]
    if s.leaf(ch):
     valid &= act in leafacts.get((ch,bit),())
     valid &= all(leaf_safe(q,bit,ch,p)for p in occ[n])
    else:
     targets=[]
     for prefix in occ[n]:
      target,trace=edge(T,q,prefix,bit)
      if target is None or any(k not in protected for k in trace):valid=False;break
      targets.append(target)
     if valid:
      if ch in fixed:valid &= all(immutable(ch,p+str(bit),t) and footprint(ch,p+str(bit),t)<=protected for p,t in zip(occ[n],targets))
      elif len(set(targets))==1:req.append((ch,targets[0]))
      else:valid=False
   if valid:reqs[n,q]=req
   else:domains[n].remove(q)
 changed=True
 while changed:
  changed=False
  for n in newnodes:
   for q in list(domains[n]):
    if any(t not in domains[ch]for ch,t in reqs[n,q]):domains[n].remove(q);changed=True
 receipt={'status':'PENDING','scope':'Synthesis and complete literal decoder prefix binding only; engine protections are inherited synthesis filters. No primitive, all-natural runtime, blank startup, calibration or candidate acceptance claimed.','source':str(a.source),'source_sha256':sha(a.source),'table':str(table),'table_sha256':sha(table),'old_source_sha256':sha(src),'engine_filter':{'path':str(ENGINE),'sha256':sha(ENGINE),'not_current_runtime_proof':True},'alias_guards_sha256':sha(guard_path),'native_repair':[81,0,0,-1,111],'relaxed_nodes':len(relaxed),'dynamic_patch189':a.patch189,'immutable_aliases':immutable_aliases,'fixed_alternatives':fixed_alternatives,'new_nodes':len(newnodes),'fixed_nodes':len(fixed),'fixed_states':len(used),'pool':pool,'protected_rows':len(protected),'helpers':len(helper),'incompatible_old':incompatible,'domain_sizes':[len(domains[n])for n in newnodes],'metrics':s.metrics(new),'code_sha256':sha(Path(__file__))}
 def finish():
  (a.output/'allocation.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps({k:receipt[k]for k in ('status','metrics','relaxed_nodes','new_nodes','fixed_nodes','states','search_nodes','timeout','solver_seconds','binding_failures')if k in receipt}),flush=True)
 if any(not d for d in domains.values()):receipt['status']='EMPTY_DOMAIN';finish();return
 # Pure-Python bounded constraint search. All-different roles plus protected-edge implications.
 started=time.monotonic();deadline=started+a.limit;visits=0;timed_out=False
 def propagate(ds):
  changed=True
  while changed:
   changed=False
   singles={}
   for n,vs in ds.items():
    if not vs:return None
    if len(vs)==1:
     q=next(iter(vs))
     if q in singles and singles[q]!=n:return None
     singles[q]=n
   for n,vs in ds.items():
    banned={q for q in vs if q in singles and singles[q]!=n}
    banned|={q for q in vs if any(t not in ds[ch] for ch,t in reqs[n,q])}
    if banned:vs-=banned;changed=True
    if not vs:return None
   for q,n in singles.items():
    for ch,t in reqs[n,q]:
     if t not in ds[ch]:return None
     if len(ds[ch])!=1:ds[ch]={t};changed=True
  # Hall feasibility via ordinary augmenting paths.
  owner={}
  def augment(n,seen):
   for q in ds[n]:
    if q in seen:continue
    seen.add(q)
    if q not in owner or augment(owner[q],seen):owner[q]=n;return True
   return False
  for n in sorted(ds,key=lambda n:len(ds[n])):
   if not augment(n,set()):return None
  return ds
 def dfs(ds):
  nonlocal visits,timed_out
  visits+=1
  if visits%16==0 and time.monotonic()>deadline:timed_out=True;return None
  ds=propagate(ds)
  if ds is None:return None
  todo=[n for n in ds if len(ds[n])>1]
  if not todo:return {n:next(iter(vs))for n,vs in ds.items()}
  n=min(todo,key=lambda n:(len(ds[n]),-sum(len(reqs[n,q])for q in ds[n])))
  for q in sorted(ds[n],key=lambda q:(-sum((q,b)in protected for b in(0,1)),q)):
   if time.monotonic()>deadline:timed_out=True;return None
   cp={k:set(v)for k,v in ds.items()};cp[n]={q}
   ans=dfs(cp)
   if ans is not None:return ans
  return None
 assignments=dfs({n:set(v)for n,v in domains.items()})
 receipt.update(solver='BOUNDED_PYTHON_CSP',solver_seconds=time.monotonic()-started,search_nodes=visits,timeout=timed_out)
 if assignments is None:receipt['status']='NO_ALLOCATION';finish();return
 mapped={n:set(qs)for n,qs in fixed.items()}
 mapped.update({n:{q}for n,q in assignments.items()})
 assert len(mapped)==len(fixed)+len(newnodes)
 N=dict(T)
 for q in range(500,500+a.fresh):
  for bit in (0,1):N[q,bit]=(bit,1,254)
 for n in newnodes:
  q=next(iter(mapped[n]))
  for bit,ch in enumerate(n):
   if(q,bit)in protected:continue
   if s.leaf(ch):
    if(ch,bit)not in defaults:receipt.update(status='MISSING_LEAF_ACTION',missing=[ch,bit]);finish();return
    N[q,bit]=defaults[ch,bit]
   else:N[q,bit]=(bit,1,min(mapped[ch]))
 assert all(N[k]==T[k]for k in protected)
 reach={0};todo=[0]
 for q in todo:
  for bit in(0,1):
   z=N[q,bit][2]
   if z!=254 and z not in reach:reach.add(z);todo.append(z)
 N={k:v for k,v in N.items()if k[0]in reach}
 failures=[];actual={}
 for p,n in paths(new):
  tape={-1:1,**{i:int(v)for i,v in enumerate(p)}};before=dict(tape);head=0;q=84
  for _ in range(10000):
   if head==len(p):break
   if head not in tape or(q,tape[head])not in N:break
   w,d,q=N[q,tape[head]];tape[head]=w;head+=d
  local_old = immutable(n,p,q) and all(N.get(k)==T[k]for k in footprint(n,p,q))
  if head!=len(p)or tape!=before or not(q in mapped[n] or local_old):failures.append({'path':p,'state':q,'allowed':sorted(mapped[n]),'head':head,'tape_changed':tape!=before})
  if head==len(p)and tape==before:
   for bit,ch in enumerate(n):
    if not s.leaf(ch):continue
    act=N.get((q,bit))
    safe=False
    for donor,roles in groups.items():
     if T[donor,bit]!=act:continue
     role=leaf_witness(donor,bit,ch,p)
     if role is None:continue
     guard=guards.get((donor,role))
     if guard and any(N.get(tuple(k))!=T[tuple(k)]for k in guard['protected_detour_rows']):continue
     safe=True;break
    if not safe:failures.append({'path':p,'state':q,'bit':bit,'leaf':list(ch),'action':act,'reason':'leaf entry has no preserved guarded witness'})
  actual[p]=q
 receipt.update(status='PREFIX_PASS'if not failures else'PREFIX_FAIL',states=len(N)//2,removed=sorted(set(q for q,_ in T)-reach),added=sorted(reach-set(q for q,_ in T)),assignments=[{'path':occ[n][0],'q':min(mapped[n])}for n in newnodes],changed_rows=[list(k)+list(N[k])for k in N if original.get(k)!=N[k]],binding_failures=failures,prefix_count=len(actual),all_protected_rows_unchanged=True)
 (a.output/'candidate.native.tm').write_bytes(b.table_bytes(N));(a.output/'prefix-map.json').write_text(json.dumps(actual,sort_keys=True)+'\n');finish()
if __name__=='__main__':main()
