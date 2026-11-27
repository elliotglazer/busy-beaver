"""Independent C1 outer-U source and actual finite-proof review."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus';M=W/'lanes/logical-basis/bb195-metatheory';START=time.monotonic()
LP='b9fe8310a15d179d771c1d418c8af8490510220e226b8c6bd4102ba528dcf273';SP='43143f98e37871c082a944a5f030550f6629d80268d5bfefb44affea8f4877ac';TP='841111fbb3eda0f9656697027cf99be2dd28b001bcccaf99e2d03c3399d3473b';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';WP='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
L=load(E/'native-c1-old-u-four-outer-linked-certificate.json',LP)
parents={'s':load(E/'native-c1-old-u-s-outer-alpha-certificate.json',SP),'t':load(E/'native-c1-old-u-t-outer-alpha-certificate.json',TP),'adapter':load(K/'native-neighborhood-probe-change-certificate.json',PP)}
old=load(K/'native-c1-whole-witness-coordinate-certificate.json',WP);X=load(K/'x0-full-definition-block-v1.json',XP)
reader=M/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
P=parents['adapter'];parent_report={}
for key,pc in parents.items():
 assert time.monotonic()-START<25 and len(pc['terms'])<50000 and len(pc['templates'])in(97,98)
 assert pc['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 assert not any(r['rule']in('HYP','SUBST','ALPHA','GATE','CODE_ALIAS_R00')for s in pc['templates']for r in s['proof'])
 if key!='adapter':
  assert pc['templates'][:97]==P['templates']and pc['terms'][:len(P['terms'])]==P['terms']and pc['parent_certificate_sha256']==PP
  assert pc['old_witness_sha256']==WP and pc['canonical_source_sha256']==XP
 done,sz,dp,counts=replay(pc)
 if key!='adapter':
  sc=pc['templates'][-1];assert not sc['parameters']and not sc['guards']and pc['roots']==[sc['name']]
  gs=[]
  for a,b in sc['disequalities']:
   x,y=pc['terms'][a],pc['terms'][b];assert x[0]==y[0]=='NUM'and type(x[1])is type(y[1])is int and x[1]>=0 and y[1]>=0 and x[1]!=y[1];gs.append(tuple(sorted((x[1],y[1]))))
  assert len(set(gs))==len(gs)
  parent_report[key]={'templates':len(done),'rows':len(sc['proof']),'guards':len(gs),'terms':len(pc['terms'])}


T=[];index={}
def mk(k,*args):
 key=(k,*args)
 if key not in index:assert len(T)<50000;index[key]=len(T);T.append(list(key))
 return index[key]
def import_from(c,i,bindings=None):
 bindings=bindings or {};memo={}
 def go(j):
  if j in bindings:return bindings[j]
  if j in memo:return memo[j]
  x=c['terms'][j]
  if x[0]=='NUM':v=mk(*x)
  else:assert x[0]in('I','R','Q','E');v=mk(x[0],go(x[1]),go(x[2]))
  memo[j]=v;return v
 return go(i)
F=mk('NUM',1);I=lambda a,b:mk('I',a,b)
def imp(i):assert T[i][0]=='I';return T[i][1:]
def both(i):
 n,f=imp(i);assert f==F;a,nb=imp(n);b,f=imp(nb);assert f==F;return a,b
def exists(i,z):
 q,f=imp(i);assert f==F;t=T[q];assert t[0]=='Q'and T[t[1]]==['NUM',z];body,f=imp(t[2]);assert f==F;return body
def allD(i,z):
 t=T[i];assert t[0]=='Q'and T[t[1]]==['NUM',z];return imp(t[2])
@lru_cache(None)
def free(i):
 z=T[i]
 if z[0]=='NUM':assert z[1]==1;return frozenset()
 if z[0]=='I':return free(z[1])|free(z[2])
 if z[0]=='R':return frozenset(T[j][1]for j in z[1:])
 assert z[0]=='Q';return free(z[2])-{T[z[1]][1]}
@lru_cache(None)
def bound_occurrences(i,x):
 z=T[i]
 if z[0]in('NUM','R'):return 0
 if z[0]=='I':return bound_occurrences(z[1],x)+bound_occurrences(z[2],x)
 return int(T[z[1]][1]==x)+bound_occurrences(z[2],x)
shadowed=[]
def lexical_free_change(root,x,y):
 @lru_cache(None)
 def go(i):
  z=T[i]
  if x not in free(i):
   if bound_occurrences(i,y)>0:shadowed.append((x,y,i))
   return i
  if z[0]=='R':return mk('R',*(mk('NUM',y)if T[j][1]==x else j for j in z[1:]))
  if z[0]=='I':return I(go(z[1]),go(z[2]))
  assert z[0]=='Q';q=T[z[1]][1]
  if q==x:return i
  assert q!=y,('actual capture',x,y,i)
  return mk('Q',z[1],go(z[2]))
 return go(root)
def change_unique_binder(root,x,y):
 assert bound_occurrences(root,x)==1
 @lru_cache(None)
 def walk(i):
  z=T[i]
  if z[0]in('NUM','R'):return i
  if z[0]=='I':return I(walk(z[1]),walk(z[2]))
  assert z[0]=='Q'
  if T[z[1]][1]==x:
   assert y not in free(z[2])-{x}
   return mk('Q',mk('NUM',y),lexical_free_change(z[2],x,y))
  return mk('Q',z[1],walk(z[2]))
 return walk(root)


# Recover actual C1 old U from its supplied same-row27/support28 witness.
sc=next(s for s in old['templates']if s['name']=='c1Coordinates_emptySourceHasTypedUCompositionWitnessFixed')
premise,out=imp(import_from(old,sc['output']));_,j=both(exists(out,27));bundle,graphs=both(exists(j,28));_,j=both(bundle);_,j=both(j);oldP,j=both(j);U0,_=both(j)
assert oldP==import_from(old,7415)and U0==import_from(old,18676)==import_from(old,old['definitions']['U_row3'])
# Recover canonical U only as a distinct source reference, not a proof output.
j=import_from(X,9457)
for v,n in((19,4),(21,4),(23,3),(25,3)):
 for z in(v,v+1):_,j=allD(j,z)
 for _ in range(n):_,j=imp(j)
_,co=imp(j);_,j=both(exists(co,27));_,j=both(exists(j,28));_,j=both(j);canonicalP,j=both(j);canonicalU,_=both(j)
assert canonicalP==import_from(X,7079)and canonicalU==import_from(X,9325)
stages=[U0]
for x,y in((40,29),(41,30),(42,31),(43,32)):stages.append(change_unique_binder(stages[-1],x,y))
assert all(free(j)=={1,27}for j in stages)and free(canonicalU)=={1,27}and stages[4]!=canonicalU and shadowed
for key,a,b in(('s',0,2),('t',2,4)):
 c=parents[key];root=c['templates'][-1]
 assert import_from(c,root['output'])==I(stages[a],stages[b])
 assert {k:import_from(c,v)for k,v in c['definitions'].items()}=={'Input':stages[a],'Output':stages[b],'OriginalOldU18676':U0,'CanonicalU9325':canonicalU}
 assert len(c['stages'])==2
 for st,k in zip(c['stages'],range(a,b)):
  assert [st['old_binder'],st['new_binder']]==[[40,29],[41,30],[42,31],[43,32]][k]
  assert import_from(c,st['input'])==stages[k]and import_from(c,st['output'])==stages[k+1]
def fields(u,vs):
 ds,j=allD(u,vs[0]);cs,j=allD(j,vs[1]);ws,j=imp(j);ps,j=imp(j);dt,j=both(exists(j,vs[2]));ct,j=both(exists(j,vs[3]));wt,j=both(j);pt,un=both(j)
 return ds,cs,ws,ps,dt,ct,wt,pt,un
original_fields=fields(U0,[40,41,42,43]);Ds,Cs,Ws,PS,Dt,Ct,Wt,PT,Un=fields(stages[4],[29,30,31,32])
assert PS==lexical_free_change(import_from(old,7436),40,29)
assert PT==lexical_free_change(import_from(old,7457),42,31)
for a,b in zip(original_fields,(Ds,Cs,Ws,PS,Dt,Ct,Wt,PT,Un)):
 for x,y in((40,29),(41,30),(42,31),(43,32)):a=lexical_free_change(a,x,y)
 assert a==b
canonical_fields=fields(canonicalU,[29,30,31,32])
assert canonical_fields==tuple(import_from(X,i)for i in(723,728,3209,8084,1006,1011,4246,9292,9301))
assert PS!=canonical_fields[3]and PT!=canonical_fields[7]and Un!=canonical_fields[8]
expected={'OriginalOldU18676':U0,'SAlignedOldU':stages[2],'FourAlignedOldU':stages[4],'CanonicalU9325':canonicalU,'AlignedOldPS':PS,'AlignedOldPT':PT,'AlignedOldUnion':Un,'AlignedOldWellS':Ws,'AlignedOldWellT':Wt}
pins={'s':SP,'t':TP,'adapter':PP};exports={'s':'c1OldUToSAlignedOldU','t':'c1SAlignedOldUToFourAlignedOldU','adapter':'composition'}

def check_link(c):
 assert c['parent_pins']==pins and c['exports']==exports and c['old_witness_sha256']==WP and c['canonical_source_sha256']==XP
 assert set(c['definitions'])==set(expected)
 for k,i in c['definitions'].items():assert import_from(c,i)==expected[k]
 proved=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   a=r['parent'];assert a in parents and r['export']==exports[a];pc=parents[a];ps=next(s for s in pc['templates']if s['name']==r['export']);args=[import_from(c,i)for i in r['args']];assert len(args)==len(ps['parameters']) and not ps['guards']
   bd=dict(zip(ps['parameters'],args))
   for u,v in ps['disequalities']:
    uu=T[import_from(pc,u,bd)];vv=T[import_from(pc,v,bd)];assert uu[0]==vv[0]=='NUM'and uu[1]!=vv[1]
   f=import_from(pc,ps['output'],bd)
  else:
   assert r['rule']=='MP';ma,mi=r['args'];assert 0<=ma<j and 0<=mi<j;a,f=imp(proved[ma]);assert a==proved[mi]
  assert f==import_from(c,r['formula']);proved.append(f)
 assert c['endpoint']==4 and len(proved)==5 and proved[4]==import_from(c,c['output'])==I(stages[0],stages[4])
 return True


assert L['format']=='concrete-c1-old-u-four-outer-linked-native-dag-v1'
check_link(L);neg=[]
def reject(name,edit):
 assert time.monotonic()-START<25;c=copy.deepcopy(L);edit(c)
 try:check_link(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError,StopIteration):neg.append(name)
 else:raise AssertionError(('accepted_corruption',name))
reject('wrong_witness_pin',lambda c:c.__setitem__('old_witness_sha256','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'))
reject('forged_S_parent',lambda c:c['parent_pins'].__setitem__('s','0'*64))
reject('unproved_import',lambda c:c['proof'][1].__setitem__('rule','HYP'))
reject('invented_substitution',lambda c:c['proof'][3].__setitem__('rule','SUBST'))
reject('wrong_middle_formula',lambda c:c['proof'][0]['args'].__setitem__(1,c['definitions']['OriginalOldU18676']))
reject('swapped_PS_PT',lambda c:c['definitions'].__setitem__('AlignedOldPS',c['definitions']['AlignedOldPT']))
reject('canonical_P_claim',lambda c:c['definitions'].__setitem__('AlignedOldPT',c['definitions']['CanonicalU9325']))
reject('dropped_arrow',lambda c:c.__setitem__('output',c['definitions']['FourAlignedOldU']))
reject('canonical_U_overclaim',lambda c:c.__setitem__('output',c['definitions']['CanonicalU9325']))
reject('future_MP',lambda c:c['proof'][2]['args'].__setitem__(1,4))
reject('reversed_final_MP',lambda c:c['proof'][4]['args'].reverse())
for alias in('s','t'):
 n=len(parents[alias]['templates'][-1]['disequalities'])
 for ix in(0,n//2,n-1):
  c=copy.deepcopy(parents[alias]);c['templates'][-1]['disequalities'].pop(ix)
  try:replay(c)
  except(AssertionError,KeyError,IndexError,TypeError,ValueError):neg.append(alias+'_omitted_guard_'+str(ix))
  else:raise AssertionError('missing guard accepted')
 for kind in('GEN','CALL','MP'):
  c=copy.deepcopy(parents[alias]);ps=c['templates'][-1]['proof'];j,r=next((j,r)for j,r in enumerate(ps)if r['rule']==kind)
  if kind=='GEN':r['args'][1]=j
  elif kind=='CALL':r['args'][0]='unsupported_alpha'
  else:r['args'][0]=j
  try:replay(c)
  except(AssertionError,KeyError,IndexError,TypeError,ValueError,StopIteration):neg.append(alias+'_wrong_'+kind)
  else:raise AssertionError('malformed native proof accepted')
assert time.monotonic()-START<25 and len(T)<50000
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C1_OUTER_U_ALPHA_PASS','certificate_sha256':LP,'parent_pins':pins,'parents':parent_report,'source_witness':WP,'source_X0':XP,'native_reader_sha256':RP,'source_U':18676,'canonical_source_U':9325,'scope_changes':[[40,29],[41,30],[42,31],[43,32]],'free_labels':[1,27],'unchanged_shadowed_subtrees':len(set(shadowed)),'linked_rows':5,'source_review_conditions':[],'required_corrections':[],'negative_controls':neg,'seconds':time.monotonic()-START,'syntax_terms':len(T),'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Exact C1 oldU18676 to four-outer-aligned old U only. Same free27; all old P/Well/Union layouts remain. No canonical U9325/P conversion, arbitrary free-coordinate transport or kernel result.'}
with(H/'c1-old-u-four-outer-independent-check.json').open('xb')as f:f.write((json.dumps(report,indent=2)+'\n').encode())
print(json.dumps(report,indent=2))
