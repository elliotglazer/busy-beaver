from pathlib import Path
import hashlib
here=Path(__file__).parent
src=here.parent/'integration'/'allocate_bounded.py'
code=src.read_text()
# Freeze root's source separately for reproducibility, without changing it.
(here/'allocate_bounded.root-snapshot.py').write_text(code)
needle=' fixed={};incompatible=[]\n'
insert=''' # Discover entire immutable decoder interpretations, including previously
 # unobserved contextual roles. Leaf witnesses use an exact old entry and guard.
 @lru_cache(None)
 def leaf_witness(q,bit,ch,p):
  for role in groups.get(q,()):
   if role[bit]!=ch:continue
   guard=guards.get((q,role))
   if guard is not None and not any(('1'+p).endswith(g)for g in guard['required_suffix_any']):continue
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
'''
assert needle in code;code=code.replace(needle,insert,1)
needle=' relaxed=[]\n'
insert=''' # Existing candidates retain their original all-occurrence proof. Seek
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
'''
assert needle in code;code=code.replace(needle,insert,1)
needle='    if (q,n)in guards:helper.update(tuple(k)for k in guards[q,n][\'protected_detour_rows\'])\n'
assert needle in code;code=code.replace(needle,'    helper.update(footprint(n,p,q))\n',1)
old="if ch in fixed:valid &= all(t in fixed[ch]for t in targets)"
new="if ch in fixed:valid &= all(immutable(ch,p+str(bit),t) and footprint(ch,p+str(bit),t)<=protected for p,t in zip(occ[n],targets))"
assert old in code;code=code.replace(old,new)
old="'relaxed_nodes':len(relaxed),'new_nodes':len(newnodes)"
new="'relaxed_nodes':len(relaxed),'immutable_aliases':immutable_aliases,'fixed_alternatives':fixed_alternatives,'new_nodes':len(newnodes)"
assert old in code;code=code.replace(old,new)
old="local_old = q in oldstates.get(n,()) and compatible(n,p,q) and all(N.get((q,bit))==T[q,bit] for bit,ch in enumerate(n) if s.leaf(ch))"
new="local_old = immutable(n,p,q) and all(N.get(k)==T[k]for k in footprint(n,p,q))"
assert old in code;code=code.replace(old,new)
# Audit every actual emitted leaf entry, not just the prefix state label.
needle="  actual[p]=q\n"
insert="""  if head==len(p)and tape==before:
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
"""
assert needle in code;code=code.replace(needle,insert,1)
(here/'allocate_immutable.py').write_text(code)
print('root_sha256',hashlib.sha256(src.read_bytes()).hexdigest())
print('new_bytes',len(code))
