"""Source and strict native checks for C1 Compose output-App child."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import json,hashlib,copy,time
H=Path(__file__).resolve().parent;START=time.monotonic()
CP='283f6fc73a1fd3a83e057e2c1df18cadda26b619f7e534e41e4b35171af9090f';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';OP='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
def load(n,p):
 raw=(H/n).read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==p;return json.loads(raw)
C=load('native-c1-compose-output-app-certificate.json',CP);P=load('native-neighborhood-probe-change-certificate.json',PP);O=load('native-c1-whole-witness-coordinate-certificate.json',OP);S=load('x0-full-definition-block-v1.json',SP)
p=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';env={'__file__':str(p)};exec(compile(p.read_text().split('SUBPIN=')[0],str(p),'exec'),env);replay=env['ns']['replay']
def parts(c,root):
 t=c['terms'];f=next(i for i,z in enumerate(t)if z==['NUM',1])
 def I(j):assert t[j][0]=='I';return t[j][1:]
 def And(j):a,z=I(j);assert z==f;x,ny=I(a);y,z=I(ny);assert z==f;return x,y
 j=root;ds=[]
 for _ in range(2):z=t[j];assert z[0]=='Q';d,j=I(z[2]);ds.append([t[z[1]][1],d])
 fw,bw=And(j);app,rest=I(fw);assert I(bw)==[rest,app];return ds,app,rest
assert O['definitions']['Compose_g32_f31_h3']==32530
od,oa,oe=parts(O,32530);nd,na,ne=parts(S,9402);assert od==[[6,6392],[7,6395]]and nd==[[29,723],[30,728]]and oa==6569 and na==2277
def check(c):
 assert time.monotonic()-START<25
 t=c['terms'];pool={tuple(z):j for j,z in enumerate(t)};I=lambda a,b:pool['I',a,b]
 assert c['parent_certificate_sha256']==PP and c['source_witness_sha256']==OP and c['full_x0_sha256']==SP
 assert t[:len(P['terms'])]==P['terms']and c['templates'][:97]==P['templates']and len(c['templates'])==99
 @lru_cache(None)
 def old(j,bound=frozenset()):
  z=O['terms'][j]
  if z[0]=='NUM':assert z[1]==1;return pool['NUM',1]
  if z[0]=='R':
   labels=[O['terms'][k][1]for k in z[1:]];labels=[({6:29,7:30}.get(v,v)if v not in bound else v)for v in labels];return pool['R',*[pool['NUM',v]for v in labels]]
  if z[0]=='I':return I(old(z[1],bound),old(z[2],bound))
  assert z[0]=='Q';v=O['terms'][z[1]][1];assert v not in(29,30);return pool['Q',pool['NUM',v],old(z[2],bound|{v})]
 @lru_cache(None)
 def target(j):
  z=S['terms'][j];return pool[tuple(z)]if z[0]=='NUM'else pool[z[0],target(z[1]),target(z[2])]
 a,b=old(oa),target(na);assert c['definitions']=={'OldOutputApp27_29_30':a,'LiteralCanonicalComposeApp2277':b}
 @lru_cache(None)
 def fv(j):
  z=t[j]
  if z[0]=='NUM':assert z[1]==1;return frozenset()
  if z[0]=='R':return frozenset(t[k][1]for k in z[1:])
  if z[0]=='I':return fv(z[1])|fv(z[2])
  assert z[0]=='Q';return fv(z[2])-{t[z[1]][1]}
 assert fv(a)==fv(b)=={1,27,29,30}
 names=['c1ComposeOutputAppOldToCanonical','c1ComposeOutputAppCanonicalToOld'];assert c['roots']==names
 for sc,name,out,count in zip(c['templates'][-2:],names,[I(a,b),I(b,a)],[81,77]):
  assert sc['name']==name and sc['output']==out and not(sc['parameters']or sc['guards'])
  guards=[]
  for x,y in sc['disequalities']:
   assert t[x][0]==t[y][0]=='NUM'and type(t[x][1])is int and type(t[y][1])is int and t[x][1]!=t[y][1];guards.append(tuple(sorted((t[x][1],t[y][1]))))
  assert len(guards)==len(set(guards))==count
  assert all(r['rule']not in('HYP','GATE','CODE_ALIAS_R00')for r in sc['proof'])
 done,sizes,depths,counts=replay(c);return {'templates':len(done),'terms':len(t),'roots':{s['name']:{'rows':len(s['proof']),'guards':len(s['disequalities'])}for s in c['templates'][-2:]},'source_compose':32530,'target_compose':9402,'old_source_app':oa,'canonical_app':na,'free_labels':[1,27,29,30]}
result=check(C);negative=[]
def bad(name,edit,native=False):
 c=copy.deepcopy(C);edit(c)
 try:(replay if native else check)(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
 else:raise AssertionError(name)
bad('wrong witness pin',lambda c:c.__setitem__('source_witness_sha256','0'*64))
bad('wrong target App field',lambda c:c['definitions'].__setitem__('LiteralCanonicalComposeApp2277',c['definitions']['OldOutputApp27_29_30']))
bad('reverse first root',lambda c:c['templates'][-2].__setitem__('output',c['templates'][-1]['output']))
bad('drop implication',lambda c:c['templates'][-2].__setitem__('output',c['definitions']['LiteralCanonicalComposeApp2277']))
for index in(-2,-1):
 bad('open HYP '+str(index),lambda c,index=index:c['templates'][index]['proof'][0].__setitem__('rule','HYP'))
 def selfmp(c,index=index):
  j,r=next((j,r)for j,r in enumerate(c['templates'][index]['proof'])if r['rule']=='MP');r['args'][0]=j
 bad('self MP '+str(index),selfmp)
 def probe(c,index=index):
  r=next(r for r in c['templates'][index]['proof']if r['rule']=='CALL'and r['args'][0]=='neighborhoodProbe100To4096');r['args'][0]='neighborhoodProbe4096To100'
 bad('wrong probe direction '+str(index),probe)
 def gen(c,index=index):
  r=next(r for r in c['templates'][index]['proof']if r['rule']=='GEN');old=r['args'][0];r['args'][0]=next(j for j,z in enumerate(c['terms'])if z==['NUM',27]and j!=old)
 bad('wrong GEN '+str(index),gen)
 for k in(0,10,20,40,60):bad('missing guard '+str((index,k)),lambda c,index=index,k=k:c['templates'][index]['disequalities'].pop(k),True)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C1_COMPOSE_OUTPUT_APP_SOURCE_NATIVE_CHECKS_PASS','certificate_sha256':CP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'result':result,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Only exact bidirectional output-App child; original outer member binders6/7 to29/30 and full Compose are not claimed.'}
p=H/'native-c1-compose-output-app-check.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
