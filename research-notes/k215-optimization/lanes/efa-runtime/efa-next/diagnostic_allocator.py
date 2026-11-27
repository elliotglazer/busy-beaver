#!/usr/bin/env python3
"""PA196-backend bounded row-protected allocator. Synthesis/prefix evidence only.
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
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"formula-encoding"/"pa196-backend"))
sys.path[:0]=[r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes\formula-encoding\pa196-backend',r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes\emitter-sharing'];import baseline as pa
import source_language as s
import source_splice as sp
import build221 as b
PA=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes\formula-encoding\pa196-backend')
GUARDDIR=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes\physical-folds')
sys.path.insert(0,str(GUARDDIR))
from ci1_tail_guard import ci1_bad_sites
LEAF_GUARDS={(r['state'],r['read'],tuple(r['opcode'])):r for r in json.loads((GUARDDIR/'pa196-all-leaf-guards.json').read_text())['records'] if r['sufficient_suffixes']}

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
 record=LEAF_GUARDS.get((q,bit,ch))
 if record and not any(('1'+prefix).endswith(g)for g in record['sufficient_suffixes']):return False
 if q==18 and bit==1 and ch==('CC',3):return prefix=='10101'
 if q==108 and bit==1:
  required={'CC':'101','CB':'001'}.get(ch[0])
  if required is not None and not ('1'+prefix+'1').endswith(required):return False
 return True

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--source',type=Path,required=True);ap.add_argument('--output',type=Path,required=True);ap.add_argument('--limit',type=int,default=30);ap.add_argument('--fresh',type=int,default=0);ap.add_argument('--relax',type=int,default=0);ap.add_argument('--engine',type=Path,required=True);a=ap.parse_args()
 ENGINE=a.engine
 a.output.mkdir(parents=True,exist_ok=False)
 table=PA/'upstream'/'PA196'/'Table.lean'
 src=PA/'sites196.json'
 T=dict(pa.T);old=pa.tree;new=s.tree(json.loads(a.source.read_text()))
 # This allocator emits the canonical bit-preserving CI1 action. Its temporary
 # marker adds one zero to the source word; six trailing zeroes are unsafe.
 # Reject only this synthesis path; other proven entry conventions may differ.
 ci1_bad=ci1_bad_sites(s.sites(new))
 if ci1_bad:
  rejected={'status':'CANONICAL_CI1_SUFFIX_REJECTED','source':str(a.source),'source_sha256':sha(a.source),'bad_sites':ci1_bad,'guard':str(GUARDDIR/'ci1_tail_guard.py'),'guard_sha256':sha(GUARDDIR/'ci1_tail_guard.py'),'scope':'Canonical CI1 synthesis filter only; no runtime or impossibility claim.'}
  (a.output/'allocation.json').write_text(json.dumps(rejected,indent=2)+'\n')
  print(json.dumps(rejected));return
 assert sha(src)=='7204b25d70f0bc6fbc5fbb19d0ccdcb3fa88f9d63fa3610ca0b1c950617d34f9'
 original=dict(T)
 groups,oldpaths=b.decoder_map(T,old);oldstates=defaultdict(set)
 for q,ns in groups.items():
  for n in ns:oldstates[n].add(q)
 guard_path=GUARDDIR/'pa196-complete-entry-guards.json'
 guards={}
 for row in json.loads(guard_path.read_text())['rows']:
  role=s.subtree(old,row['source_prefix'])
  assert hashlib.sha256(s.compact(s.sites(role))).hexdigest()==row['role_sha256']
  assert role in groups[row['state']]
  guards[row['state'],role]=row
 occ=defaultdict(list)
 for p,n in paths(new):occ[n].append(p)
 @lru_cache(None)
 def compatible(n,p,q):
  if q not in oldstates.get(n,()):return False
  guard=guards.get((q,n))
  if guard is not None and not any(('1'+p).endswith(g)for g in guard['required_suffix_any']):return False
  if guard is not None and 'required_full_prefix_any' in guard and p not in guard['required_full_prefix_any']:return False
  for bit,ch in enumerate(n):
   if s.leaf(ch):
    if not leaf_safe(q,bit,ch,p):return False
    continue
   z,_=edge(T,q,p,bit)
   if z is None or not compatible(ch,p+str(bit),z):return False
  return True
 fixed={};incompatible=[]
 for n,ps in occ.items():
  options={q for q in oldstates.get(n,())if any(compatible(n,p,q)for p in ps)}
  if options and all(any(compatible(n,p,q)for q in options)for p in ps):fixed[n]=options
  elif n in oldstates:incompatible.append({'path':ps[0],'size':sp.size(n),'states':sorted(oldstates[n])})
 relaxed=[]
 if a.relax:
  for n in list(fixed):
   if sp.size(n)<=a.relax and all(len(groups[q])==1 and q!=84 for q in fixed[n]):
    relaxed.append(n);del fixed[n]
 # A retained original parent can use a contextual child entry. A newly
 # compiled parent uses one direct destination per bit across its occurrences.
 # If no old child entry works uniformly there, synthesize a universal child.
 forced=[];changed=True
 while changed:
  changed=False
  for n in occ:
   if n in fixed:continue
   for bit,ch in enumerate(n):
    if s.leaf(ch)or ch not in fixed:continue
    if not any(all(compatible(ch,p+str(bit),q)for p in occ[n])for q in fixed[ch]):
     forced.append(ch);del fixed[ch];changed=True
 newnodes=[n for n in occ if n not in fixed]
 used=set().union(*fixed.values()) if fixed else set()
 pool=sorted({q for q,bit in T}-used)+list(range(500,500+a.fresh))
 protected=set()
 engine_data=json.loads(ENGINE.read_text())
 assert not engine_data.get('failures')
 for r in engine_data.get('rows',engine_data.get('protected_rows',[])):
  if isinstance(r,dict):
   k=(r['q'],r['read']);assert T[k]==(r['write'],r['direction'],r['target'])
  else:k=tuple(r)
  assert k in T;protected.add(k)
 # Retained roles depend on their entire local execution, including child
 # entries whose source subtree has no globally compatible fixed state.
 @lru_cache(None)
 def footprint(n,p,q):
  assert compatible(n,p,q)
  rows={(q,0),(q,1)}
  guard=guards.get((q,n))
  if guard:rows.update(tuple(k)for k in guard['protected_detour_rows'])
  for bit,ch in enumerate(n):
   if s.leaf(ch):
    rec=LEAF_GUARDS.get((q,bit,ch))
    if rec:rows.update(tuple(k)for k in rec['protected_detour_rows'])
    continue
   z,trace=edge(T,q,p,bit);assert z is not None
   rows.update(trace);rows.update(footprint(ch,p+str(bit),z))
  return frozenset(rows)
 helper=set()
 for n,qs in fixed.items():
  for p in occ[n]:
   for q in qs:
    if compatible(n,p,q):helper.update(footprint(n,p,q))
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
      if ch in fixed:valid &= all(t in fixed[ch] and compatible(ch,p+str(bit),t) and footprint(ch,p+str(bit),t)<=protected for p,t in zip(occ[n],targets))
      elif len(set(targets))==1:req.append((ch,targets[0]))
      else:valid=False
   if valid:reqs[n,q]=req
   else:domains[n].remove(q)
 print('ROOT BEFORE PROP', {q:[(occ[ch],t,t in domains[ch]) for ch,t in req] for (n,q),req in reqs.items() if n==new},flush=True)
 changed=True
 while changed:
  changed=False
  for n in newnodes:
   for q in list(domains[n]):
    if any(t not in domains[ch]for ch,t in reqs[n,q]):
     if q<500:print('REMOVED',q,occ[n],[(occ[ch],t)for ch,t in reqs[n,q]if t not in domains[ch]],flush=True)
     domains[n].remove(q);changed=True
 receipt={'status':'PENDING','scope':'Synthesis and complete literal decoder prefix binding only; engine protections are inherited synthesis filters. No primitive, all-natural runtime, blank startup, calibration or candidate acceptance claimed.','source':str(a.source),'source_sha256':sha(a.source),'table':str(table),'table_sha256':sha(table),'old_source_sha256':sha(src),'engine_filter':{'path':str(ENGINE),'sha256':sha(ENGINE),'not_current_runtime_proof':True},'alias_guards_sha256':sha(guard_path),'native_start':74,'decoder_root':84,'native_table_sha256':hashlib.sha256(b.table_bytes(T,start=74)).hexdigest(),'relaxed_nodes':len(relaxed),'forced_universal_children':len(forced),'collectively_fixed_nodes':sum(not any(all(compatible(n,p,q)for p in occ[n])for q in qs)for n,qs in fixed.items()),'new_nodes':len(newnodes),'fixed_nodes':len(fixed),'fixed_states':len(used),'pool':pool,'protected_rows':len(protected),'helpers':len(helper),'full_retained_footprints_protected':True,'guarded_leaf_audit':True,'incompatible_old':incompatible,'domain_sizes':[len(domains[n])for n in newnodes],'metrics':s.metrics(new),'code_sha256':sha(Path(__file__))}
 def finish():
  (a.output/'allocation.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps({k:receipt[k]for k in ('status','metrics','relaxed_nodes','new_nodes','fixed_nodes','states','search_nodes','timeout','solver_seconds')if k in receipt}),flush=True)
 if any(not d for d in domains.values()):
  receipt['status']='EMPTY_DOMAIN';receipt['empty_diagnostic']=[{'paths':occ[n],'requirements':{q:[(occ[ch],t,list(domains[ch]))for ch,t in reqs.get((n,q),[])]for q in pool if (n,q) in reqs}}for n,d in domains.items()if not d];finish();return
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
    # PA196's outer CC3 is a proven source-control shortcut at this exact
    # path; its entry is not interchangeable with the generic CC3 action.
    if ch==('CC',3)and bit==1 and all(p=='10101'for p in occ[n]):N[q,bit]=T[18,1]
    else:N[q,bit]=defaults[ch,bit]
   else:
    choices=mapped[ch] if ch not in fixed else {v for v in mapped[ch] if all(compatible(ch,p+str(bit),v)for p in occ[n])}
    assert choices,('No common child entry',occ[n][0],bit)
    N[q,bit]=(bit,1,min(choices))
 assert all(N[k]==T[k]for k in protected)
 reach={74};todo=[74]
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
  local_old = q in oldstates.get(n,()) and compatible(n,p,q) and all(N.get(k)==T[k]for k in footprint(n,p,q))
  if head!=len(p)or tape!=before or not(q in mapped[n] or local_old):failures.append({'path':p,'state':q,'allowed':sorted(mapped[n]),'head':head,'tape_changed':tape!=before})
  if head==len(p)and tape==before:
   for bit,ch in enumerate(n):
    if not s.leaf(ch):continue
    act=N.get((q,bit));safe=False
    for donor,roles in groups.items():
     if T[donor,bit]!=act or not leaf_safe(donor,bit,ch,p):continue
     for role in roles:
      if role[bit]!=ch:continue
      guard=guards.get((donor,role))
      if guard:
       if not any(('1'+p).endswith(g)for g in guard['required_suffix_any']):continue
       if 'required_full_prefix_any' in guard and p not in guard['required_full_prefix_any']:continue
       if any(N.get(tuple(k))!=T[tuple(k)]for k in guard['protected_detour_rows']):continue
      rec=LEAF_GUARDS.get((donor,bit,ch))
      if rec and any(N.get(tuple(k))!=T[tuple(k)]for k in rec['protected_detour_rows']):continue
      safe=True;break
     if safe:break
    if not safe:failures.append({'path':p,'state':q,'bit':bit,'leaf':list(ch),'action':act,'reason':'No unchanged guarded donor entry'})
  actual[p]=q
 receipt.update(status='PREFIX_PASS'if not failures else'PREFIX_FAIL',states=len(N)//2,removed=sorted(set(q for q,_ in T)-reach),added=sorted(reach-set(q for q,_ in T)),assignments=[{'path':occ[n][0],'q':min(mapped[n])}for n in newnodes],changed_rows=[list(k)+list(N[k])for k in N if original.get(k)!=N[k]],binding_failures=failures,prefix_count=len(actual),all_protected_rows_unchanged=True)
 (a.output/'candidate.native.tm').write_bytes(b.table_bytes(N,start=74));(a.output/'prefix-map.json').write_text(json.dumps(actual,sort_keys=True)+'\n');finish()
if __name__=='__main__':main()
