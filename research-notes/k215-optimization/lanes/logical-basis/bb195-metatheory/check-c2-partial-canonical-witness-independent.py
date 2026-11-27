"""Independent source and closed finite-parent review of partial C2 witness."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
START=time.monotonic();H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus'
PIN='83f204507cddef975bdc29966c4c77776fbd7f82186f61e460a1d753c1249097';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';OP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
SPECS={
'helpers':(K/'native-c2-existential-assembly-helpers-certificate.json','e9e2f0107287a077b5428bdc21e492343ba2fad43567146134e6eb3d253b017d'),
'side':(K/'native-c2-witness-sideconditions-certificate.json','8b0a3a463802279404f6ff1f06b7793d7bb8518c15f079d1efcf36e89f21cd03'),
'witness':(K/'native-c2-canonical-empty-supplied-witness-certificate.json','a7b288eb50822379cafbed454020a16934b56a85773138e0fc86e80b31bec32c'),
'support':(K/'native-actual-c2-witness-support-certificate.json','f33735e890391d347f4ab9faae0543f6b4ec95c1016e3a70e210a0e64a530c2d'),
'edges':(K/'native-actual-c2-constant-edge-certificate.json','43f098ccbdcb3c953378f98e4120c9be92340cec309fa4d7d20234ac7afc8688'),
'fun.range':(E/'native-actual-c2-range-conversion-certificate.json','f2a4662f9955d27d91e9d513a55261550c31831c0d07728f3afeb1b0a4f799d6'),
'fun.total':(E/'native-actual-c2-total-conversion-certificate.json','7d6e3ad7969b887213dcbbad26d792fdf820af6a224ceb5460a3ed7ac602a81a'),
'fun.adapter':(E/'native-c2-conjunction-adapter-certificate.json','dffbc09ccc49a8c36cb8d68c8d14f995539387f6cf3bc67245da2e05d851993f')}
FP='8d7d3aa095f7d2b9f7d5378ebe797cecca404ab5bd47196f3de856fc7e4bc429'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
L=load(K/'native-c2-partial-canonical-witness-linked-certificate.json',PIN);S=load(K/'x0-full-definition-block-v1.json',SP);O=load(K/'native-c2-whole-witness-coordinate-certificate.json',OP);P=load(K/'native-neighborhood-probe-change-certificate.json',PP);FC=load(E/'native-actual-c2-fun-linked-certificate.json',FP);certs={k:load(*v)for k,v in SPECS.items()}
assert L['parent_pins']=={**{k:v[1]for k,v in SPECS.items()},'fun':FP}and L['full_x0_sha256']==SP
for name,n in [('helpers',103),('side',101)]:
 c=certs[name];assert len(c['templates'])==n and c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']and c['source_pin']==P['source_pin']
ct=[];pool={};bt=[];bp={}
u=H/'check-native-actual-c2-constant-edge-independent.py';assert hashlib.sha256(u.read_bytes()).hexdigest()=='b0628b645f966ba14a218e24766edd2e490e5dcb879f9b115598949196f07711'
names={'mk','canon','imp','conj','allguard','exists','bind','db','fv','bound'}
exec(compile(ast.Module(body=[n for n in ast.parse(u.read_text()).body if isinstance(n,ast.FunctionDef)and n.name in names],type_ignores=[]),str(u),'exec'))
num=lambda n:mk('NUM',n);F=num(1);i=lambda a,b:mk('I',a,b);q=lambda x,a:mk('Q',num(x),a);qp=lambda x,a:mk('Q',x,a);neg=lambda a:i(a,F);And=lambda a,b:neg(i(a,neg(b)));Ex=lambda x,a:neg(q(x,neg(a)));Exp=lambda x,a:neg(qp(x,neg(a)))
lm=canon(L['terms']);sm=canon(S['terms']);om=canon(O['terms']);maps={k:canon(c['terms'])for k,c in certs.items()};fm=canon(FC['terms']);defs={k:lm[v]for k,v in L['definitions'].items()}
# Independently recover both source witnesses and each field from actual bodies.
HH=sm[S['roots']['EmptyClass_X17']];j=sm[S['roots']['X0Constant_X17']]
for z in(19,20,21):_,j=allguard(j,z)
for _ in range(5):_,j=imp(j)
fullnew=j;Dn,j=conj(exists(j,22));Cn,j=conj(exists(j,23));Wn,j=conj(j);Pn,j=conj(j);Un,j=conj(j);Fn,Ed=conj(j)
assert [Dn,Cn,Wn,Pn,Un,Fn,Ed]==[sm[x]for x in(24,29,9646,11490,13199,13385,13437)]
os=next(s for s in O['templates']if s['name']=='c2Coordinates_emptySourceHasTypedUConstantMapWitnessFixed');_,old=imp(om[os['output']]);Do,j=conj(exists(old,22));Bo=exists(j,23);bundle,fg=conj(Bo);Co,j=conj(bundle);Wo,j=conj(j);Po,j=conj(j);Uo,j=conj(j);Cl,j=conj(j);EC,NA=conj(j);Fo,Eo=conj(fg)
assert Po==om[7415]and Uo==om[18676]and fv(Po)==fv(Uo)=={1,22}
Bn=And(Cn,And(Wn,And(Po,And(Uo,And(Fn,Ed)))));new=Ex(22,And(Dn,Ex(23,Bn)));support=i(And(Do,And(Co,Wo)),And(Dn,And(Cn,Wn)));funmap=i(Fo,Fn);edgemap=i(HH,Ed)
expecteddefs={'CanonicalEmptyClass17':HH,'OldDomain22':Do,'ActualDomain22':Dn,'OldSupportBody23':Bo,'PartialCanonicalSupportBody23':Bn,'OldP22':Po,'OldU22':Uo,'ActualFun':Fn,'ActualEdges':Ed,'SupportMap':support,'FunMap':funmap,'EdgeMap':edgemap,'OldExistential22_23':old,'PartialCanonicalExistential22_23':new,'ActualP22':Pn,'ActualU22':Un,'ActualCanonicalC2Output':fullnew}
assert defs==expecteddefs and lm[L['output']]==i(HH,new)and new!=fullnew and Po!=Pn and Uo!=Un
assert fv(HH)=={1,17}and {22,23}<=bound(HH)and 22 not in fv(HH)and 23 not in fv(HH)
assert fv(Do)==fv(Dn)=={1,22}and fv(Bo)==fv(Bn)=={1,17,19,20,22,23}and fv(new)=={1,17,19,20}
# Inspect every generic helper conclusion, independently of its producer.
hm=maps['helpers'];hs={s['name']:s for s in certs['helpers']['templates']}
for name in certs['helpers']['roots']:
 sc=hs[name];ps=[hm[t]for t in sc['parameters']];assert not sc['guards']and not sc['disequalities']
 if name=='nativeC2ConditionalExists':
  h,x,a,b=ps;out=i(i(h,qp(x,h)),i(qp(x,i(h,i(a,b))),i(h,i(Exp(x,a),Exp(x,b)))))
 elif name=='nativeC2PairVacuity':
  h,d,x=ps;out=i(i(h,qp(x,h)),i(i(d,qp(x,d)),i(And(h,d),qp(x,And(h,d)))))
 elif name=='nativeC2Uncurry':
  h,d,t=ps;out=i(i(h,i(d,t)),i(And(h,d),t))
 elif name=='nativeC2OuterRowMap':
  h,do,dn,ea,eb=ps;out=i(i(do,dn),i(i(And(h,do),i(ea,eb)),i(h,i(And(do,ea),And(dn,eb)))))
 elif name=='nativeC2GuardedMP':
  h,a,b=ps;out=i(i(h,i(a,b)),i(i(h,a),i(h,b)))
 else:assert name=='nativeC2KnownFieldsPointwise'and not ps;out=i(support,i(funmap,i(edgemap,i(HH,i(Do,i(Bo,Bn))))))
 assert hm[sc['output']]==out
expectedside={'canonicalEmptyClass17VacuousAt22':i(HH,q(22,HH)),'canonicalEmptyClass17VacuousAt23':i(HH,q(23,HH)),'oldWitnessDomain22VacuousAt23':i(Do,q(23,Do)),'oldWitnessDomain22ToActualC2Domain22':i(Do,Dn)}
for sc in certs['side']['templates'][97:]:
 assert not sc['parameters']and not sc['guards']and maps['side'][sc['output']]==expectedside[sc['name']]
 for a,b in sc['disequalities']:assert certs['side']['terms'][a][0]==certs['side']['terms'][b][0]=='NUM'and certs['side']['terms'][a][1]!=certs['side']['terms'][b][1]
# Read the independently accepted exact R00 overlay. Stop before old test artifacts.
rp=H/'check-native-irreflexivity-r00.py';RP='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='p'for t in st.targets):break
 body.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay_alias'];verified={};rulecounts={}
for key,c in certs.items():
 assert time.monotonic()-START<25;verified[key],_,_,rulecounts[key]=replay(c)
# Closed imports are instantiated symbolically from checked templates. This
# reader does not accept arbitrary named propositions, loose guard flags or HYP.
def native(alias,name,args):
 c=certs[alias];assert name in c['roots'];s=verified[alias][name];assert len(args)==len(s['parameters'])and not s['guards'];sub=dict(zip(s['parameters'],args))
 @lru_cache(None)
 def v(j):
  if j in sub:return sub[j]
  t=c['terms'][j]
  if t[0]=='NUM':return mk(*t)
  assert t[0]in('I','Q','R','E');return mk(t[0],v(t[1]),v(t[2]))
 for x,y in s['disequalities']:
  u,w=ct[v(x)],ct[v(y)];assert u[0]==w[0]=='NUM'and u[1]!=w[1]
 return v(s['output'])
def run(packet,call,expect):
 terms=canon(packet['terms']);out=[]
 for j,row in enumerate(packet['proof']):
  rule=row['rule'];args=row['args']
  if rule=='CALL':f=call(row['parent'],row['export'],[terms[t]for t in args])
  elif rule=='MP':
   assert len(args)==2 and all(type(k)is int and 0<=k<j for k in args);a,b=imp(out[args[0]]);assert a==out[args[1]];f=b
  else:
   assert rule=='GEN'and len(args)==2;z,k=args;assert type(k)is int and 0<=k<j and ct[terms[z]][0]=='NUM';f=mk('Q',terms[z],out[k])
  assert f==terms[row['formula']];out.append(f)
 assert packet['endpoint']==len(out)-1 and out[-1]==terms[packet['output']]==expect
 return out
assert FC['parent_pins']=={k:SPECS['fun.'+k][1]for k in('range','total','adapter')}and len(FC['proof'])==5
funproof=run(FC,lambda a,n,x:native('fun.'+a,n,x),funmap)
def call(alias,name,args):
 if alias=='fun':assert name=='actualC2FunConversion'and not args;return funproof[-1]
 return native(alias,name,args)
def check(packet):
 assert packet['parent_pins']==L['parent_pins']and packet['full_x0_sha256']==SP
 pm=canon(packet['terms']);assert {k:pm[v]for k,v in packet['definitions'].items()}==expecteddefs
 return run(packet,call,i(HH,new))
rows=check(L);assert len(rows)==31 and [j for j,r in enumerate(L['proof'])if r['rule']=='GEN']==[9,22]
assert rows[8]==i(And(HH,Do),i(Bo,Bn))and rows[9]==q(23,rows[8])and rows[14]==i(And(HH,Do),q(23,And(HH,Do)))
assert rows[17]==i(And(HH,Do),i(Ex(23,Bo),Ex(23,Bn)))and rows[21]==i(HH,i(And(Do,Ex(23,Bo)),And(Dn,Ex(23,Bn))))and rows[22]==q(22,rows[21])
assert rows[26]==i(HH,i(old,new))and rows[27]==i(HH,old)and rows[30]==i(HH,new)
negative=[]
def reject(packet,label,fn=check):
 assert time.monotonic()-START<25
 try:fn(packet)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for mode in('wrong_pin','new_P','new_U','full_C2','drop_H','invent_supplier','wrong_inner_context','inner_binder22','outer_binder23','drop_pair_vacuity','GEN_open_HYP','GEN9_wrong','GEN22_wrong','selfMP30','forwardMP','wrong_witness_export','omit_Dold22_vacuity'):
 b=copy.deepcopy(L);ts=b['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
 def term(*z):
  if z not in ix:ix[z]=len(ts);ts.append(list(z))
  return ix[z]
 if mode=='wrong_pin':b['parent_pins']['witness']='0'*64
 elif mode=='new_P':b['definitions']['OldP22']=b['definitions']['ActualP22']
 elif mode=='new_U':b['definitions']['OldU22']=b['definitions']['ActualU22']
 elif mode=='full_C2':b['output']=term('I',b['definitions']['CanonicalEmptyClass17'],b['definitions']['ActualCanonicalC2Output'])
 elif mode=='drop_H':b['output']=b['definitions']['PartialCanonicalExistential22_23']
 elif mode=='invent_supplier':b['proof'][0]['export']='FullPAndUSupplier'
 elif mode=='wrong_inner_context':b['proof'][15]['args'][0]=b['definitions']['CanonicalEmptyClass17']
 elif mode=='inner_binder22':b['proof'][15]['args'][1]=ix['NUM',22]
 elif mode=='outer_binder23':b['proof'][24]['args'][1]=ix['NUM',23]
 elif mode=='drop_pair_vacuity':b['proof'][16]['args'][1]=10
 elif mode=='GEN_open_HYP':b['proof'][8]['rule']='HYP'
 elif mode=='GEN9_wrong':b['proof'][9]['args'][0]=ix['NUM',22]
 elif mode=='GEN22_wrong':b['proof'][22]['args'][0]=ix['NUM',23]
 elif mode=='selfMP30':b['proof'][30]['args'][0]=30
 elif mode=='forwardMP':b['proof'][2]['args'][0]=6
 elif mode=='wrong_witness_export':b['proof'][27]['export']='fixedC2WitnessSupportToActualSupport'
 else:b['proof'][11]['export']='canonicalEmptyClass17VacuousAt23'
 reject(b,mode)
for alias,idx,mode in [('side',97,'guard'),('side',98,'guard'),('side',99,'guard'),('side',100,'guard'),('helpers',97,'GEN'),('helpers',98,'MP'),('helpers',102,'HYP')]:
 b=copy.deepcopy(certs[alias]);sc=b['templates'][idx]
 if mode=='guard':del sc['disequalities'][0]
 elif mode=='GEN':next(r for r in sc['proof']if r['rule']=='GEN')['args'][1]=len(sc['proof'])
 elif mode=='MP':
  j,r=next((j,r)for j,r in enumerate(sc['proof'])if r['rule']=='MP');r['args'][0]=j
 else:sc['proof'][0]['rule']='HYP'
 reject(b,alias+'_'+str(idx)+'_'+mode,replay)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_PARTIAL_CANONICAL_C2_WITNESS_PASS','certificate_sha256':PIN,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reader_sha256':RP,'source_sha256':SP,'whole_witness_sha256':OP,'parent_pins':L['parent_pins'],'native_parent_templates':{k:len(v)for k,v in verified.items()},'linked_Fun_rows':5,'final_rows':31,'GEN_rows':[9,22],'same_witness_labels':[22,23],'canonical_fields':[24,29,9646,13385,13437],'retained_old_fields':[7415,18676],'exact_helper_statements':6,'side_conditions':list(expectedside),'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Actual partial canonical same-witness supply only. Old P/U remain literal; full C2/X0/Zero/J not proved.'}
assert report['seconds']<25
out=H/'c2-partial-canonical-witness-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
