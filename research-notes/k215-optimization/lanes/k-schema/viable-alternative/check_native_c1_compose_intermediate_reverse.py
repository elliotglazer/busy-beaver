"""Exact source and native checks for C1 Compose intermediate reverse leaf."""

from pathlib import Path

from functools import lru_cache

from collections import Counter

from datetime import datetime,timezone

import json,hashlib,copy,time

H=Path(__file__).resolve().parent;START=time.monotonic()

CP='cf26f6a93c6d14c65b549a2038a40a0b72ad7f5fd3e04836ab186104dbbf0810';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';OP='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'

def load(n,p):

 raw=(H/n).read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==p;return json.loads(raw)

C=load('native-c1-compose-intermediate-reverse-certificate.json',CP);P=load('native-neighborhood-probe-change-certificate.json',PP);O=load('native-c1-whole-witness-coordinate-certificate.json',OP);S=load('x0-full-definition-block-v1.json',SP)

p=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';env={'__file__':str(p)};exec(compile(p.read_text().split('SUBPIN=')[0],str(p),'exec'),env);replay=env['ns']['replay']

def extract(c,root):

 t=c['terms'];f=next(i for i,z in enumerate(t)if z==['NUM',1])

 def I(j):assert t[j][0]=='I';return t[j][1:]

 def And(j):a,z=I(j);assert z==f;x,ny=I(a);y,z=I(ny);assert z==f;return x,y

 j=root;ds=[]

 for _ in range(2):z=t[j];assert z[0]=='Q';d,j=I(z[2]);ds.append([t[z[1]][1],d])

 fw,bw=And(j);app,rest=I(fw);assert I(bw)==[rest,app]

 q,z=I(rest);assert z==f and t[q][0]=='Q';label=t[t[q][1]][1];body,z=I(t[q][2]);assert z==f;d,ab=And(body);a,b=And(ab)

 return ds,rest,label,d,a,b

od,oe,ov,odomain,of,og=extract(O,32530);nd,ne,nv,ndomain,nf,ng=extract(S,9402)

assert od==[[6,6392],[7,6395]]and nd==[[29,723],[30,728]]and(oe,ov,odomain,of,og)==(32521,33,30840,30891,32512)and(ne,nv,ndomain,nf,ng)==(9393,31,1006,2933,2770)

def check(c):

 assert time.monotonic()-START<25

 t=c['terms'];pool={tuple(z):j for j,z in enumerate(t)};I=lambda a,b:pool['I',a,b]

 assert c['parent_certificate_sha256']==PP and c['source_witness_sha256']==OP and c['full_x0_sha256']==SP

 assert t[:len(P['terms'])]==P['terms']and c['templates'][:97]==P['templates']and len(c['templates'])==98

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

 a,b=old(oe),target(ne);assert c['definitions']=={'OldIntermediateAtMembers29_30':a,'LiteralCanonicalIntermediate9393':b}

 @lru_cache(None)

 def fv(j):

  z=t[j]

  if z[0]=='NUM':assert z[1]==1;return frozenset()

  if z[0]=='R':return frozenset(t[k][1]for k in z[1:])

  if z[0]=='I':return fv(z[1])|fv(z[2])

  assert z[0]=='Q';return fv(z[2])-{t[z[1]][1]}

 assert fv(a)==fv(b)=={1,23,25,29,30}

 sc=c['templates'][-1];name='c1ComposeIntermediateCanonicalToOld';assert c['roots']==[name]and sc['name']==name and sc['output']==I(b,a)and not(sc['parameters']or sc['guards'])

 guards=[]

 for x,y in sc['disequalities']:

  assert t[x][0]==t[y][0]=='NUM'and type(t[x][1])is int and type(t[y][1])is int and t[x][1]!=t[y][1];guards.append(tuple(sorted((t[x][1],t[y][1]))))

 assert len(guards)==len(set(guards))==98

 assert all(r['rule']not in('HYP','GATE','CODE_ALIAS_R00')for r in sc['proof'])

 done,sizes,depths,counts=replay(c);return {'templates':len(done),'terms':len(t),'rows':len(sc['proof']),'guards':len(guards),'rules':dict(Counter(r['rule']for r in sc['proof'])),'source_exists':oe,'canonical_exists':ne,'source_apps':[of,og],'canonical_apps':[nf,ng],'paid_binder_change':[31,33],'free_labels':[1,23,25,29,30]}

result=check(C);negative=[]

def bad(name,edit,native=False):

 c=copy.deepcopy(C);edit(c)

 try:(replay if native else check)(c)

 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)

 else:raise AssertionError(name)

bad('wrong witness pin',lambda c:c.__setitem__('source_witness_sha256','0'*64))

bad('replace actual target by old exists',lambda c:c['definitions'].__setitem__('LiteralCanonicalIntermediate9393',c['definitions']['OldIntermediateAtMembers29_30']))

bad('drop antecedent',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['LiteralCanonicalIntermediate9393']))

bad('open HYP',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'))

def selfmp(c):

 j,r=next((j,r)for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='MP');r['args'][0]=j

bad('self MP',selfmp)

def gen(c):

 p={tuple(z):i for i,z in enumerate(c['terms'])};r=next(r for r in c['templates'][-1]['proof']if r['rule']=='GEN'and r['args'][0]==p['NUM',33]);r['args'][0]=p['NUM',31]

bad('undo paid intermediate binder in GEN',gen)

def call(c):

 r=next(r for r in c['templates'][-1]['proof']if r['rule']=='CALL'and r['args'][0]=='nativeSpecializationQuantifiedInputs');r['args'][1][0]=r['args'][1][1]

bad('collide specialization labels',call)

for k in(0,1,10,20,30,40,50,60,70,80,90,97):bad('native missing guard '+str(k),lambda c,k=k:c['templates'][-1]['disequalities'].pop(k),True)

assert time.monotonic()-START<25

report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C1_COMPOSE_INTERMEDIATE_REVERSE_SOURCE_NATIVE_CHECKS_PASS','certificate_sha256':CP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'result':result,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Only reverse exact intermediate-existential child. Forward is separately proved; original outer member binder changes, full Compose and P/U remain separate.'}

p=H/'native-c1-compose-intermediate-reverse-check.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))

