"""Source/capture and strict native checks for both whole-P outer binders."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import json,hashlib,copy,time
H=Path(__file__).resolve().parent;START=time.monotonic()
CP='39b2264ae1ec5c42bb94046fc34131b0e13379e047595ed27c57508259271ebd';FP='326d57a8975dd8278e06b0e4e8683c77f825ec3e4a96840c257b69b93e8b5e91';BP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';OP='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'
def load(n,p):
 raw=(H/n).read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==p;return json.loads(raw)
C=load('native-c1-whole-p-both-outer-certificate.json',CP);P=load('native-c1-whole-p-first-outer-certificate.json',FP);B=load('native-neighborhood-probe-change-certificate.json',BP);O=load('native-c1-whole-witness-coordinate-certificate.json',OP)
p=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';env={'__file__':str(p)};exec(compile(p.read_text().split('SUBPIN=')[0],str(p),'exec'),env);replay=env['ns']['replay']
def check(c):
 assert time.monotonic()-START<25
 assert c['parent_certificate_sha256']==FP and c['templates'][:98]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']
 assert P['parent_certificate_sha256']==BP and P['templates'][:97]==B['templates']and P['terms'][:len(B['terms'])]==B['terms']
 t=list(c['terms']);pool={tuple(z):i for i,z in enumerate(t)}
 def mk(k,*args):
  z=(k,*args)
  if z not in pool:pool[z]=len(t);t.append(list(z))
  return pool[z]
 @lru_cache(None)
 def imp_source(j):
  z=O['terms'][j];return mk(*z)if z[0]=='NUM'else mk(z[0],imp_source(z[1]),imp_source(z[2]))
 @lru_cache(None)
 def fv(j):
  z=t[j]
  if z[0]=='NUM':assert z[1]==1;return frozenset()
  if z[0]=='R':return frozenset(t[k][1]for k in z[1:])
  if z[0]=='I':return fv(z[1])|fv(z[2])
  assert z[0]=='Q';return fv(z[2])-{t[z[1]][1]}
 @lru_cache(None)
 def labs(j):
  z=t[j]
  if z[0]=='NUM':return frozenset()
  if z[0]=='R':return frozenset(t[k][1]for k in z[1:])
  if z[0]=='I':return labs(z[1])|labs(z[2])
  return labs(z[2])|{t[z[1]][1]}
 captures=[]
 @lru_cache(None)
 def sub(j,x,y):
  z=t[j]
  if x==y or z[0]=='NUM':return j
  if z[0]=='R':return mk('R',*[mk('NUM',y if t[k][1]==x else t[k][1])for k in z[1:]])
  if z[0]=='I':return mk('I',sub(z[1],x,y),sub(z[2],x,y))
  v=t[z[1]][1];b=z[2]
  if v==x or x not in fv(b):return j
  if v!=y:return mk('Q',z[1],sub(b,x,y))
  w=1+max({x,y}|set(labs(b)));captures.append((v,w));return mk('Q',mk('NUM',w),sub(sub(b,y,w),x,y))
 original=imp_source(7415);assert t[original][0]=='Q'and t[t[original][1]]==['NUM',17]
 first=mk('Q',mk('NUM',29),sub(t[original][2],17,29));d,q=t[t[first][2]][1:];assert t[q][0]=='Q'and t[t[q][1]]==['NUM',21]
 final=mk('Q',mk('NUM',29),mk('I',d,mk('Q',mk('NUM',30),sub(t[q][2],21,30))))
 assert c['definitions']=={'OriginalP7415':original,'FirstOuter29P':first,'OuterAlignedOldP29_30':final}
 assert fv(original)==fv(first)==fv(final)=={1,27}
 def peel(j):
  fields=[]
  for label in(29,30):
   z=t[j];assert z[0]=='Q'and t[z[1]]==['NUM',label];z=t[z[2]];assert z[0]=='I';fields.append(z[1]);j=z[2]
  for _ in range(2):z=t[j];assert z[0]=='I';fields.append(z[1]);j=z[2]
  return fields,j
 fields,p0=peel(final);assert p0==sub(imp_source(7385),17,29)and fv(p0)=={1,29}
 roots=[(97,'c1WholePFirstOuter17To29',mk('I',original,first),59),(98,'c1WholePBothOuterBinders',mk('I',original,final),106)]
 assert c['roots']==[roots[-1][1]]and len(c['templates'])==99
 for idx,name,out,count in roots:
  sc=c['templates'][idx];assert sc['name']==name and sc['output']==out and not(sc['parameters']or sc['guards']);guards=[]
  for a,b in sc['disequalities']:
   assert t[a][0]==t[b][0]=='NUM'and t[a][1]!=t[b][1];guards.append(tuple(sorted((t[a][1],t[b][1]))))
  assert len(guards)==len(set(guards))==count
  assert not any(r['rule']=='HYP'for r in sc['proof'])
 done,_,_,_=replay(c)
 return {'templates':len(done),'first_rows':len(c['templates'][97]['proof']),'combined_rows':len(c['templates'][98]['proof']),'first_guards':59,'combined_guards':106,'final_old_fields':fields,'final_old_P0':p0,'free_labels':[1,27],'P0_free_labels':[1,29],'capture_renamings':captures}
result=check(C);negative=[]
def bad(name,edit,native=False):
 c=copy.deepcopy(C);edit(c)
 try:(replay if native else check)(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(name)
bad('wrong parent pin',lambda c:c.__setitem__('parent_certificate_sha256','0'*64))
bad('wrong final definition',lambda c:c['definitions'].__setitem__('OuterAlignedOldP29_30',c['definitions']['FirstOuter29P']))
bad('drop implication',lambda c:c['templates'][98].__setitem__('output',c['definitions']['OuterAlignedOldP29_30']))
for idx in(97,98):
 bad('open HYP '+str(idx),lambda c,idx=idx:c['templates'][idx]['proof'][0].__setitem__('rule','HYP'),True)
 def gen(c,idx=idx):
  pool={tuple(z):i for i,z in enumerate(c['terms'])};r=next(r for r in c['templates'][idx]['proof']if r['rule']=='GEN');r['args'][0]=pool['NUM',27]
 bad('wrong GEN '+str(idx),gen,True)
 def selfmp(c,idx=idx):
  k,r=next((k,r)for k,r in enumerate(c['templates'][idx]['proof'])if r['rule']=='MP');r['args'][0]=k
 bad('self MP '+str(idx),selfmp,True)
 for k in(0,10,20,40,58):bad('missing guard '+str((idx,k)),lambda c,idx=idx,k=k:c['templates'][idx]['disequalities'].pop(k),True)
assert time.monotonic()-START<25
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'C1_WHOLE_P_OUTER_SOURCE_NATIVE_CHECKS_PASS','certificate_sha256':CP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'result':result,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Paid full-P outer17/21->29/30 only; old P0 and all old guard meanings retained. Canonical P7079 remains unproved.'}
o=H/'native-c1-whole-p-both-outer-check.json';assert not o.exists();o.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
