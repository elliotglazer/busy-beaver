"""Rechecked finite-parent link to the actual same C2 witness, keeping old P/U."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import json,hashlib,copy,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';START=time.monotonic()
SPECS={
 'helpers':(H/'native-c2-existential-assembly-helpers-certificate.json','e9e2f0107287a077b5428bdc21e492343ba2fad43567146134e6eb3d253b017d'),
 'side':(H/'native-c2-witness-sideconditions-certificate.json','8b0a3a463802279404f6ff1f06b7793d7bb8518c15f079d1efcf36e89f21cd03'),
 'witness':(H/'native-c2-canonical-empty-supplied-witness-certificate.json','a7b288eb50822379cafbed454020a16934b56a85773138e0fc86e80b31bec32c'),
 'support':(H/'native-actual-c2-witness-support-certificate.json','f33735e890391d347f4ab9faae0543f6b4ec95c1016e3a70e210a0e64a530c2d'),
 'edges':(H/'native-actual-c2-constant-edge-certificate.json','43f098ccbdcb3c953378f98e4120c9be92340cec309fa4d7d20234ac7afc8688'),
 'fun.range':(E/'native-actual-c2-range-conversion-certificate.json','f2a4662f9955d27d91e9d513a55261550c31831c0d07728f3afeb1b0a4f799d6'),
 'fun.total':(E/'native-actual-c2-total-conversion-certificate.json','7d6e3ad7969b887213dcbbad26d792fdf820af6a224ceb5460a3ed7ac602a81a'),
 'fun.adapter':(E/'native-c2-conjunction-adapter-certificate.json','dffbc09ccc49a8c36cb8d68c8d14f995539387f6cf3bc67245da2e05d851993f')}
def load(p,pin):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
certs={k:load(*v)for k,v in SPECS.items()};FUPIN='8d7d3aa095f7d2b9f7d5378ebe797cecca404ab5bd47196f3de856fc7e4bc429';fun=load(E/'native-actual-c2-fun-linked-certificate.json',FUPIN)
XPIN='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';source=load(H/'x0-full-definition-block-v1.json',XPIN)
reader=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1'
env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);replay=env['ns']['replay']
verified={}
for k,c in certs.items():
 assert time.monotonic()-START<25
 done,_,_,_=replay(c);verified[k]=done
terms=[];pool={}
def T(k,*args):
 key=(k,*args)
 if key not in pool:
  assert len(terms)<50000 and time.monotonic()-START<25;pool[key]=len(terms);terms.append(list(key))
 return pool[key]
def ci(c,i,binding=None):
 binding=binding or {};memo={}
 def go(j):
  if j in binding:return binding[j]
  if j in memo:return memo[j]
  t=c['terms'][j]
  if t[0]=='NUM':v=T(*t)
  else:assert t[0]in('I','R','Q','E');v=T(t[0],go(t[1]),go(t[2]))
  memo[j]=v;return v
 return go(i)
F=T('NUM',1);I=lambda a,b:T('I',a,b);N=lambda a:I(a,F);A=lambda a,b:N(I(a,N(b)));Q=lambda z,a:T('Q',T('NUM',z),a);EX=lambda z,a:N(Q(z,N(a)))
def native_call(alias,name,args):
 s=verified[alias][name];assert name in certs[alias]['roots'];assert len(args)==len(s['parameters']) and not s['guards'];binding=dict(zip(s['parameters'],args))
 for u,v in s['disequalities']:
  uu=terms[ci(certs[alias],u,binding)];vv=terms[ci(certs[alias],v,binding)];assert uu[0]==vv[0]=='NUM' and uu[1]!=vv[1]
 return ci(certs[alias],s['output'],binding)
# The linked Fun theorem itself is rechecked from its actual three native parents.
assert fun['parent_pins']=={k:SPECS['fun.'+k][1]for k in ('range','total','adapter')}
fchecked=[]
for j,r in enumerate(fun['proof']):
 if r['rule']=='CALL':
  alias='fun.'+r['parent'];assert r['export']==fun['exports'][r['parent']]
  f=native_call(alias,r['export'],[ci(fun,i)for i in r['args']])
 else:
  assert r['rule']=='MP';ma,mi=r['args'];assert 0<=ma<j and 0<=mi<j;z=terms[fchecked[ma]];assert z[0]=='I' and z[1]==fchecked[mi];f=z[2]
 assert f==ci(fun,r['formula']);fchecked.append(f)
assert fun['endpoint']==4 and len(fchecked)==5 and fchecked[4]==ci(fun,fun['output'])
funoutput=fchecked[4]
helper=certs['helpers'];defs={k:ci(helper,i)for k,i in helper['definitions'].items()}
HH,Do,Dn,Bo,Bn=[defs[k]for k in ('CanonicalEmptyClass17','OldDomain22','ActualDomain22','OldSupportBody23','PartialCanonicalSupportBody23')]
assert HH==ci(source,source['roots']['EmptyClass_X17']) and funoutput==defs['FunMap']
Eo=EX(23,Bo);En=EX(23,Bn);Ro=A(Do,Eo);Rn=A(Dn,En);Old=EX(22,Ro);New=EX(22,Rn)
w=certs['witness'];assert Old==ci(w,w['definitions']['ActualConstantWitness22_23'])
# Independent shape extraction of full canonical C2 output. Only P/U differ.
def split_and(i):
 t=terms[i];assert t[0]=='I' and t[2]==F;m=terms[t[1]];nb=terms[m[2]];assert m[0]==nb[0]=='I' and nb[2]==F;return m[1],nb[1]
def split_ex(i,z):
 t=terms[i];assert t[0]=='I' and t[2]==F;q=terms[t[1]];assert q[0]=='Q' and terms[q[1]]==['NUM',z];n=terms[q[2]];assert n[0]=='I' and n[2]==F;return n[1]
c2=ci(source,source['roots']['X0Constant_X17'])
for z in (19,20,21):
 t=terms[c2];assert t[0]=='Q'and terms[t[1]]==['NUM',z];body=terms[t[2]];assert body[0]=='I';c2=body[2]
for _ in range(5):assert terms[c2][0]=='I';c2=terms[c2][2]
dn,exs=split_and(split_ex(c2,22));fullB=split_ex(exs,23);cn,tmp=split_and(fullB);wn,tmp=split_and(tmp);pn,tmp=split_and(tmp);un,tmp=split_and(tmp);fn,ed=split_and(tmp)
assert dn==Dn and fn==defs['ActualFun'] and ed==defs['ActualEdges'] and pn==ci(source,11490)and un==ci(source,13199)
assert Bn==A(cn,A(wn,A(defs['OldP22'],A(defs['OldU22'],A(fn,ed)))))
rows=[]
def output(alias,name,args):
 if alias=='fun':assert name=='actualC2FunConversion'and not args;return funoutput
 return native_call(alias,name,args)
def call(alias,name,args=()):
 f=output(alias,name,list(args));rows.append({'rule':'CALL','parent':alias,'export':name,'args':list(args),'formula':f});return len(rows)-1
def mp(ma,mi):
 z=terms[rows[ma]['formula']];assert z[0]=='I'and z[1]==rows[mi]['formula'];rows.append({'rule':'MP','args':[ma,mi],'formula':z[2]});return len(rows)-1
def gen(z,j):
 assert 0<=j<len(rows);rows.append({'rule':'GEN','args':[T('NUM',z),j],'formula':Q(z,rows[j]['formula'])});return len(rows)-1
def apply(p,*xs):
 for x in xs:p=mp(p,x)
 return p
p=call('helpers','nativeC2KnownFieldsPointwise');sp=call('support','fixedC2WitnessSupportToActualSupport');p=mp(p,sp)
fp=call('fun','actualC2FunConversion');p=mp(p,fp);ep=call('edges','emptyClass17ImpliesActualC2ConstantEdges');p=mp(p,ep)
u=call('helpers','nativeC2Uncurry',(HH,Do,I(Bo,Bn)));inner=mp(u,p);qinner=gen(23,inner)
h23=call('side','canonicalEmptyClass17VacuousAt23');d23=call('side','oldWitnessDomain22VacuousAt23');pair=apply(call('helpers','nativeC2PairVacuity',(HH,Do,T('NUM',23))),h23,d23)
innerex=apply(call('helpers','nativeC2ConditionalExists',(A(HH,Do),T('NUM',23),Bo,Bn)),pair,qinner)
dconv=call('side','oldWitnessDomain22ToActualC2Domain22');outer=apply(call('helpers','nativeC2OuterRowMap',(HH,Do,Dn,Eo,En)),dconv,innerex);qouter=gen(22,outer)
h22=call('side','canonicalEmptyClass17VacuousAt22');outerex=apply(call('helpers','nativeC2ConditionalExists',(HH,T('NUM',22),Ro,Rn)),h22,qouter)
wp=call('witness','canonicalEmptyClass17SuppliesActualConstantWitness22_23');final=apply(call('helpers','nativeC2GuardedMP',(HH,Old,New)),outerex,wp)
assert rows[final]['formula']==I(HH,New)
pins={k:v[1]for k,v in SPECS.items()};pins['fun']=FUPIN
link={'format':'concrete-c2-partial-canonical-witness-linked-native-v1','parent_pins':pins,'terms':terms,'proof':rows,'endpoint':final,'output':I(HH,New),'definitions':{**defs,'OldExistential22_23':Old,'PartialCanonicalExistential22_23':New,'ActualP22':pn,'ActualU22':un,'ActualCanonicalC2Output':c2},'full_x0_sha256':XPIN,'meaning':'Canonical EmptyClass17 supplies the same Ex22/Ex23 witness with canonical domains, Well, Fun and constant edges; P and U retain exact supplied old definitions. No unproved conversion premise is added.'}
def check(packet):
 assert packet['parent_pins']==pins and packet['terms']==terms and packet['definitions']==link['definitions']and packet['full_x0_sha256']==XPIN
 checked=[]
 for j,r in enumerate(packet['proof']):
  if r['rule']=='CALL':f=output(r['parent'],r['export'],r['args'])
  elif r['rule']=='GEN':
   z,k=r['args'];assert 0<=k<j and terms[z][0]=='NUM'and type(terms[z][1])is int;f=T('Q',z,checked[k])
  else:
   assert r['rule']=='MP';ma,mi=r['args'];assert 0<=ma<j and 0<=mi<j;z=terms[checked[ma]];assert z[0]=='I'and z[1]==checked[mi];f=z[2]
  assert f==r['formula'];checked.append(f)
 assert packet['endpoint']==len(checked)-1 and checked[-1]==packet['output']==I(HH,New)
 return True
check(link);negative=[]
def bad(label,edit):
 q=copy.deepcopy(link);edit(q)
 try:check(q)
 except (AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError(label)
bad('wrong witness pin',lambda q:q['parent_pins'].__setitem__('witness','0'*64))
bad('invented parent',lambda q:q['proof'][0].__setitem__('parent','unproved'))
bad('invented P conversion',lambda q:q['proof'][0].__setitem__('export','PoldImpliesCanonicalP'))
bad('drop canonical premise',lambda q:q.__setitem__('output',New))
bad('claim complete canonical C2',lambda q:q.__setitem__('output',I(HH,c2)))
bad('swap stored P identity',lambda q:q['definitions'].__setitem__('OldP22',pn))
bad('swap stored U identity',lambda q:q['definitions'].__setitem__('OldU22',un))
for j in [i for i,r in enumerate(rows)if r['rule']=='GEN']:
 bad('wrong GEN label '+str(j),lambda q,j=j:q['proof'][j]['args'].__setitem__(0,T('NUM',17)))
for j in [i for i,r in enumerate(rows)if r['rule']=='MP'][::4]:
 bad('self MP '+str(j),lambda q,j=j:q['proof'][j]['args'].__setitem__(0,j))
for j in [i for i,r in enumerate(rows)if r['rule']=='CALL'and r['export']=='nativeC2ConditionalExists']:
 bad('wrong existential binder '+str(j),lambda q,j=j:q['proof'][j]['args'].__setitem__(1,T('NUM',24)))
bad('HYP under GEN',lambda q:q['proof'][0].__setitem__('rule','HYP'))
# Native side-condition and generic-helper corruption checks are real replays.
for alias,idx,kind in [('side',97,'GEN'),('side',98,'guard'),('side',100,'guard'),('helpers',97,'GEN'),('helpers',102,'MP')]:
 q=copy.deepcopy(certs[alias]);sc=q['templates'][idx]
 if kind=='guard':del sc['disequalities'][0]
 elif kind=='GEN':next(r for r in sc['proof']if r['rule']=='GEN')['args'][1]=len(sc['proof'])
 else:
  j,r=next((i,r)for i,r in enumerate(sc['proof'])if r['rule']=='MP');r['args'][0]=j
 try:replay(q)
 except (AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append('native '+alias+' '+str(idx)+' '+kind)
 else:raise AssertionError((alias,idx,kind))
assert time.monotonic()-START<25
raw=(json.dumps(link,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20
out=H/'native-c2-partial-canonical-witness-linked-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'PARTIAL_CANONICAL_WITNESS_LINKED_NATIVE_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'rows':len(rows),'GEN_rows':[i for i,r in enumerate(rows)if r['rule']=='GEN'],'parent_template_counts':{k:len(v)for k,v in verified.items()},'parent_pins':pins,'negative_controls':negative,'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'remaining_exact_fields':{'old_P_source':7415,'actual_P_source':11490,'old_U_source':18676,'actual_U_source':13199}}
out=H/'native-c2-partial-canonical-witness-linked-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
