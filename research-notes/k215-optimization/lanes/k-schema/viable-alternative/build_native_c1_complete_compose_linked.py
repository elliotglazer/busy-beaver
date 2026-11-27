"""Exact C1 Compose32530 to9402 by finite replayed native parents."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import json,hashlib,copy,time
H=Path(__file__).resolve().parent;START=time.monotonic()
PINS={'outer':'fb31dbd3bbbded5a04f1a5381d02f2bcebd99a002b87b9be19d22cf6fb92db56','app':'283f6fc73a1fd3a83e057e2c1df18cadda26b619f7e534e41e4b35171af9090f','forward':'471ace682cd8fcbda202a3bbc27a349075b58f8abf38bf968c14aafb6ed8526f','reverse':'cf26f6a93c6d14c65b549a2038a40a0b72ad7f5fd3e04836ab186104dbbf0810','helpers':'32d63778760feea445e61062af1bd238407fb347dc4848e0d79181b67840b307'}
FILES={'outer':'native-c1-compose-both-outer-certificate.json','app':'native-c1-compose-output-app-certificate.json','forward':'native-c1-compose-intermediate-forward-certificate.json','reverse':'native-c1-compose-intermediate-reverse-certificate.json','helpers':'native-c1-compose-assembly-helpers-certificate.json'}
def load(n,p):
 raw=(H/n).read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==p;return json.loads(raw)
parents={k:load(FILES[k],pin)for k,pin in PINS.items()};O=load('native-c1-whole-witness-coordinate-certificate.json','4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86');S=load('x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f')
first=load('native-c1-compose-outer6to29-certificate.json','6771addbf61f88cc0ed7e105b5146a4611eccc0686016acd5bcaba46f33bcef6');base=load('native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c')
assert first['templates'][:97]==base['templates']and first['terms'][:len(base['terms'])]==base['terms'];assert parents['outer']['templates'][:98]==first['templates']and parents['outer']['terms'][:len(first['terms'])]==first['terms']
for k in('app','forward','reverse','helpers'):assert parents[k]['templates'][:97]==base['templates']and parents[k]['terms'][:len(base['terms'])]==base['terms']
p=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';env={'__file__':str(p)};exec(compile(p.read_text().split('SUBPIN=')[0],str(p),'exec'),env);replay=env['ns']['replay'];done={}
for k,c in parents.items():done[k]=replay(c)[0]
T=[];pool={}
def mk(k,*a):
 key=(k,*a)
 if key not in pool:assert len(T)<50000 and time.monotonic()-START<25;pool[key]=len(T);T.append(list(key))
 return pool[key]
def imp(a,b):return mk('I',a,b)
def im(c,j,binding=None):
 binding=binding or {};memo={}
 def go(i):
  if i in binding:return binding[i]
  if i in memo:return memo[i]
  z=c['terms'][i]
  if z[0]=='NUM':v=mk(*z)
  else:assert z[0]in('I','Q','R','E');v=mk(z[0],go(z[1]),go(z[2]))
  memo[i]=v;return v
 return go(j)
F=mk('NUM',1);N=lambda a:imp(a,F);AND=lambda a,b:N(imp(a,N(b)));IFF=lambda a,b:AND(imp(a,b),imp(b,a))
ALLOWED={'outer':['c1ComposeBothOuterBinders'],'app':['c1ComposeOutputAppOldToCanonical','c1ComposeOutputAppCanonicalToOld'],'forward':['c1ComposeIntermediateOldToCanonical'],'reverse':['c1ComposeIntermediateCanonicalToOld'],'helpers':['c1ComposeIffMap','c1ComposeImplicationMap','c1ComposeCanonicalDomain29ToOld','c1ComposeCanonicalDomain30ToOld','distribution','composition']}
def out(k,name,args):
 assert name in ALLOWED[k];s=done[k][name];assert len(args)==len(s['parameters'])and not s['guards'];bm=dict(zip(s['parameters'],args))
 for a,b in s['disequalities']:
  x,y=T[im(parents[k],a,bm)],T[im(parents[k],b,bm)];assert x[0]==y[0]=='NUM'and type(x[1])is int and type(y[1])is int and x[1]!=y[1]
 return im(parents[k],s['output'],bm)
orig=im(O,32530);canonical=im(S,9402);o=out('outer','c1ComposeBothOuterBinders',[]);assert T[o][0]=='I'and T[o][1]==orig;aligned=T[o][2]
def layers(j):
 ds=[]
 for label in(29,30):
  z=T[j];assert z[0]=='Q'and T[z[1]]==['NUM',label];i=T[z[2]];assert i[0]=='I';ds.append(i[1]);j=i[2]
 return *ds,j
Do29,Do30,Mo=layers(aligned);Dn29,Dn30,Mn=layers(canonical)
a=out('app','c1ComposeOutputAppOldToCanonical',[]);Po,Pn=T[a][1:];assert out('app','c1ComposeOutputAppCanonicalToOld',[])==imp(Pn,Po)
f=out('forward','c1ComposeIntermediateOldToCanonical',[]);Eo,En=T[f][1:];assert out('reverse','c1ComposeIntermediateCanonicalToOld',[])==imp(En,Eo)
assert Mo==IFF(Po,Eo)and Mn==IFF(Pn,En)
assert out('helpers','c1ComposeCanonicalDomain29ToOld',[])==imp(Dn29,Do29)and out('helpers','c1ComposeCanonicalDomain30ToOld',[])==imp(Dn30,Do30)
rows=[]
def call(k,name,args=()):
 f=out(k,name,list(args));rows.append({'rule':'CALL','parent':k,'export':name,'args':list(args),'formula':f});return len(rows)-1
def mp(a,b):
 z=T[rows[a]['formula']];assert z[0]=='I'and z[1]==rows[b]['formula'];rows.append({'rule':'MP','args':[a,b],'formula':z[2]});return len(rows)-1
def gen(label,p):
 # All earlier rows are closed CALLs, MPs, or GENs; no assumption row exists.
 x=mk('NUM',label);rows.append({'rule':'GEN','args':[x,p],'formula':mk('Q',x,rows[p]['formula'])});return len(rows)-1
def apply(p,*xs):
 for x in xs:p=mp(p,x)
 return p
m=call('helpers','c1ComposeIffMap',(Po,Pn,Eo,En));m=apply(m,call('app','c1ComposeOutputAppOldToCanonical'),call('app','c1ComposeOutputAppCanonicalToOld'),call('forward','c1ComposeIntermediateOldToCanonical'),call('reverse','c1ComposeIntermediateCanonicalToOld'));assert rows[m]['formula']==imp(Mo,Mn)
p=call('helpers','c1ComposeImplicationMap',(Do30,Mo,Dn30,Mn));p=apply(p,call('helpers','c1ComposeCanonicalDomain30ToOld'),m);old30,new30=imp(Do30,Mo),imp(Dn30,Mn);q=gen(30,p);p=mp(call('helpers','distribution',(old30,new30,mk('NUM',30))),q);Qold,Qnew=mk('Q',mk('NUM',30),old30),mk('Q',mk('NUM',30),new30);assert rows[p]['formula']==imp(Qold,Qnew)
p=apply(call('helpers','c1ComposeImplicationMap',(Do29,Qold,Dn29,Qnew)),call('helpers','c1ComposeCanonicalDomain29ToOld'),p);old29,new29=imp(Do29,Qold),imp(Dn29,Qnew);q=gen(29,p);p=mp(call('helpers','distribution',(old29,new29,mk('NUM',29))),q);assert rows[p]['formula']==imp(aligned,canonical)
p=apply(call('helpers','composition',(orig,aligned,canonical)),call('outer','c1ComposeBothOuterBinders'),p);assert rows[p]['formula']==imp(orig,canonical)
link={'format':'native-c1-complete-compose-linked-v1','terms':T,'parent_pins':PINS,'proof':rows,'endpoint':p,'output':imp(orig,canonical),'definitions':{'OriginalCompose32530':orig,'PaidOuter29_30Compose':aligned,'CanonicalCompose9402':canonical,'OldMatrix':Mo,'CanonicalMatrix':Mn},'meaning':'Exact source supplied Compose32530 implies literal C1 Compose9402, using paid outer binders, both App/intermediate directions, actual domain conversions, and closed GEN. P/U, output Fun and full C1 remain separate.'}
def check(c):
 assert c['parent_pins']==PINS and c['terms']==T and c['definitions']==link['definitions'];acc=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':f=out(r['parent'],r['export'],r['args'])
  elif r['rule']=='MP':
   a,b=r['args'];assert 0<=a<j and 0<=b<j;z=T[acc[a]];assert z[0]=='I'and z[1]==acc[b];f=z[2]
  else:
   assert r['rule']=='GEN';x,a=r['args'];assert T[x][0]=='NUM'and type(T[x][1])is int and T[x][1]>=0 and 0<=a<j;f=mk('Q',x,acc[a])
  assert f==r['formula'];acc.append(f)
 assert c['endpoint']==len(rows)-1 and len(acc)==len(rows)and acc[-1]==c['output']==imp(orig,canonical)
check(link);negative=[]
def bad(name,edit):
 c=copy.deepcopy(link);edit(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
 else:raise AssertionError(name)
bad('wrong outer parent pin',lambda c:c['parent_pins'].__setitem__('outer','0'*64))
bad('omit source implication',lambda c:c.__setitem__('output',canonical))
bad('substitute aligned endpoint for original',lambda c:c['definitions'].__setitem__('OriginalCompose32530',aligned))
bad('invent native parent theorem',lambda c:c['proof'][0].__setitem__('export','unproved_compose'))
for idx,r in enumerate(rows):
 if r['rule']=='GEN':bad('wrong GEN '+str(idx),lambda c,idx=idx:c['proof'][idx]['args'].__setitem__(0,mk('NUM',33)))
for idx in [j for j,r in enumerate(rows)if r['rule']=='MP'][::3]:bad('self MP '+str(idx),lambda c,idx=idx:c['proof'][idx]['args'].__setitem__(0,idx))
for name in('c1ComposeOutputAppCanonicalToOld','c1ComposeIntermediateCanonicalToOld','c1ComposeCanonicalDomain29ToOld','c1ComposeCanonicalDomain30ToOld','c1ComposeBothOuterBinders'):
 idx=next(j for j,r in enumerate(rows)if r['rule']=='CALL'and r['export']==name);bad('unavailable '+name,lambda c,idx=idx:c['proof'][idx].__setitem__('rule','HYP'))
# Native corruptions of the newly paid outer binders and helpers are checked too.
def nativebad(alias,name,edit):
 c=copy.deepcopy(parents[alias]);edit(c)
 try:replay(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
 else:raise AssertionError(name)
for scidx in(97,98,99):
 nativebad('outer','missing paid outer guard '+str(scidx),lambda c,scidx=scidx:c['templates'][scidx]['disequalities'].pop(0))
 def chgen(c,scidx=scidx):
  pool={tuple(z):i for i,z in enumerate(c['terms'])};r=next(r for r in c['templates'][scidx]['proof']if r['rule']=='GEN');r['args'][0]=pool['NUM',27]
 nativebad('outer','wrong paid outer GEN '+str(scidx),chgen)
for scidx in range(97,101):nativebad('helpers','changed helper endpoint '+str(scidx),lambda c,scidx=scidx:c['templates'][scidx].__setitem__('output',c['templates'][scidx-1]['output']))
assert time.monotonic()-START<25
raw=(json.dumps(link,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20
p=H/'native-c1-complete-compose-linked-certificate.json';assert not p.exists();p.write_bytes(raw)
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'EXACT_C1_COMPOSE_NATIVE_LINK_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(T),'rows':len(rows),'parent_pins':PINS,'native_parent_template_counts':{k:len(v)for k,v in done.items()},'closed_GEN_rows':[i for i,r in enumerate(rows)if r['rule']=='GEN'],'negative_controls':negative,'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Exact Compose32530->9402 only. Output Fun/P/U and whole C1 remain separate.'}
p=H/'native-c1-complete-compose-linked-generation.json';assert not p.exists();p.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
