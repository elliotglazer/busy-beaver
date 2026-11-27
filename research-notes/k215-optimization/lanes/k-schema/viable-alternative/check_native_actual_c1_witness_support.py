"""Bounded exact-source and native replay for actual C1 witness support."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import json,hashlib,copy,time
H=Path(__file__).resolve().parent;START=time.monotonic()
CP='0cfbb305967f5578506fd872d31124755eb0a9556d308685936254bd78a2eca5';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';OP='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
def load(name,pin):
 raw=(H/name).read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load('native-actual-c1-witness-support-certificate.json',CP);P=load('native-neighborhood-probe-change-certificate.json',PP);O=load('native-c1-whole-witness-coordinate-certificate.json',OP);S=load('x0-full-definition-block-v1.json',SP)
p=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';e={'__file__':str(p)};exec(compile(p.read_text().split('SUBPIN=')[0],str(p),'exec'),e);replay=e['ns']['replay']
def pars(c):
 t=c['terms'];f=next(i for i,z in enumerate(t)if z==['NUM',1])
 def imp(i):assert t[i][0]=='I';return t[i][1:]
 def both(i):
  a,z=imp(i);assert z==f;x,ny=imp(a);y,z=imp(ny);assert z==f;return x,y
 def ex(i,label):
  q,z=imp(i);assert z==f and t[q][0]=='Q'and t[t[q][1]]==['NUM',label];b,z=imp(t[q][2]);assert z==f;return b
 def allD(i,label):assert t[i][0]=='Q'and t[t[i][1]]==['NUM',label];return imp(t[i][2])
 return imp,both,ex,allD
i,a,ex,_=pars(O);sc=next(z for z in O['templates']if z['name']=='c1Coordinates_emptySourceHasTypedUCompositionWitnessFixed');prem,c=i(sc['output']);assert prem==O['definitions']['SourcePremise'];o1,q=a(ex(c,27));body=ex(q,28);bundle,graphs=a(body);o2,r=a(bundle);o3,r=a(r);assert[o1,o2,o3]==[6544,6548,6563]
i,a,ex,allD=pars(S);q=S['roots']['X0Composition_X17'];assert q==9457
for row,support,extras in((19,20,[503,3017,5077,5097]),(21,22,[717,4005,6102,6107]),(23,24,[851,5042,7112]),(25,26,[1134,6069,8117])):
 _,q=allD(q,row);_,q=allD(q,support)
 for g in extras:x,q=i(q);assert x==g
ante,q=i(q);assert ante==8320 and q==9426;n1,q=a(ex(q,27));n2,q=a(ex(q,28));n3,q=a(q);assert[n1,n2,n3]==[589,594,2210]
def check(c):
 assert time.monotonic()-START<25
 t=c['terms'];pool={tuple(z):j for j,z in enumerate(t)};f=pool['NUM',1];I=lambda a,b:pool['I',a,b];A=lambda a,b:I(I(a,I(b,f)),f)
 assert c['parent_certificate_sha256']==PP and c['old_witness_sha256']==OP and c['full_x0_sha256']==SP
 assert c['templates'][:97]==P['templates']and t[:len(P['terms'])]==P['terms']and len(c['templates'])==98
 def importer(src):
  @lru_cache(None)
  def go(j):
   z=src['terms'][j];return pool[tuple(z)]if z[0]=='NUM'else pool[z[0],go(z[1]),go(z[2])]
  return go
 old=importer(O);new=importer(S);of=list(map(old,[o1,o2,o3]));nf=list(map(new,[n1,n2,n3]));left=A(of[0],A(of[1],of[2]));right=A(nf[0],A(nf[1],nf[2]))
 expected=dict(zip(['OldType27_28','CanonicalC1Type27_28','OldDomain27','OldDomain28','OldWell27_28','CanonicalC1Domain27','CanonicalC1Domain28','CanonicalC1Well27_28'],[left,right,*of,*nf]));assert c['definitions']==expected
 z=c['templates'][-1];name='actualC1WitnessSupportToCanonicalSupport';assert c['roots']==[name]and z['name']==name and not(z['parameters']or z['guards'])and z['output']==I(left,right)
 @lru_cache(None)
 def fv(j):
  z=t[j]
  if z[0]=='NUM':assert z[1]==1;return frozenset()
  if z[0]=='R':return frozenset(t[k][1]for k in z[1:])
  if z[0]=='I':return fv(z[1])|fv(z[2])
  assert z[0]=='Q';return fv(z[2])-{t[z[1]][1]}
 assert fv(left)==fv(right)=={1,27,28};assert fv(nf[0])=={1,27}and fv(nf[1])=={1,28}
 assert S['terms'][S['terms'][n1][1]]==['NUM',28]and S['terms'][S['terms'][n2][1]]==['NUM',29]
 guards=[]
 for a,b in z['disequalities']:
  assert t[a][0]==t[b][0]=='NUM'and type(t[a][1])is int and type(t[b][1])is int and t[a][1]!=t[b][1];guards.append(tuple(sorted((t[a][1],t[b][1]))))
 assert len(guards)==len(set(guards))==113
 assert not any(r['rule']in('HYP','CODE_ALIAS_R00','GATE')for r in z['proof'])
 done,sizes,depths,counts=replay(c)
 return {'templates':len(done),'terms':len(t),'rows':len(z['proof']),'guards':len(guards),'rules':dict(Counter(r['rule']for r in z['proof'])),'fields_old':[o1,o2,o3],'fields_canonical':[n1,n2,n3],'tree_nodes':sizes[name],'tree_depth':depths[name]}
result=check(C);negative=[]
def bad(label,edit,native_only=False):
 c=copy.deepcopy(C);edit(c)
 try:(replay if native_only else check)(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(label)
bad('wrong witness pin',lambda c:c.__setitem__('old_witness_sha256','0'*64))
bad('drop source domain bundle',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['CanonicalC1Type27_28']))
bad('swap target row/support',lambda c:c['definitions'].__setitem__('CanonicalC1Domain27',c['definitions']['CanonicalC1Domain28']))
bad('replace canonical Well by old',lambda c:c['definitions'].__setitem__('CanonicalC1Well27_28',c['definitions']['OldWell27_28']))
bad('remove old support',lambda c:c['definitions'].__setitem__('OldDomain28',c['definitions']['OldDomain27']))
bad('open HYP',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'))
def selfmp(c):
 k,r=next((k,r)for k,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='MP');r['args'][0]=k
bad('self MP',selfmp)
def gen(c):
 ts=c['terms'];pool={tuple(z):j for j,z in enumerate(ts)};r=next(r for r in c['templates'][-1]['proof']if r['rule']=='GEN'and r['args'][0]==pool['NUM',29]);r['args'][0]=pool['NUM',28]
bad('capture changed GEN29 to28',gen)
def probe(c):
 r=next(r for r in c['templates'][-1]['proof']if r['rule']=='CALL'and r['args'][0]=='neighborhoodProbe100To4096');r['args'][0]='neighborhoodProbe4096To100'
bad('wrong probe direction',probe)
for index in(0,1,10,20,30,40,50,60,70,80,90,100,112):bad('native missing guard '+str(index),lambda c,index=index:c['templates'][-1]['disequalities'].pop(index),True)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C1_SUPPORT_SOURCE_AND_NATIVE_CHECKS_PASS','certificate_sha256':CP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'result':result,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Only exact actual C1 D27/D28/Well fields to canonical589/594/2210. No P/U, output Fun/Compose, or full clause claim.'}
out=H/'native-actual-c1-witness-support-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
