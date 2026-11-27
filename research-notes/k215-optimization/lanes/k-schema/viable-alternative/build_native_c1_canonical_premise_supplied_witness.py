"""Canonical EC/Fun consume the actual C1 same-witness composition theorem."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import json,hashlib,copy,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';START=time.monotonic()
PINS={'empty':'18dfa1772d64443596b5ef79668bfb057b3b9c185940ea03d6d1f9371d1271c5','range':'81e30fb2892303a5947e6ac4ea74237f1150fb661434da1da2df6c6265f4b1c6','total':'9118b4d8a643da3204074138ebf374fecf5905c54b903317f2e6a8d35e4a10ec','conjunction':'dffbc09ccc49a8c36cb8d68c8d14f995539387f6cf3bc67245da2e05d851993f','logic':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c','witness':'4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'}
PATHS={'empty':H/'native-c2-canonical-empty-antecedent-certificate.json','range':H/'native-c1-canonical-range-input-certificate.json','total':H/'native-c1-canonical-total-input-certificate.json','conjunction':E/'native-c2-conjunction-adapter-certificate.json','logic':H/'native-neighborhood-probe-change-certificate.json','witness':H/'native-c1-whole-witness-coordinate-certificate.json'}
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
parents={k:load(PATHS[k],pin)for k,pin in PINS.items()};FP='132bcefa0deaa7d922c0045a506fc2d9bc933f71ceea8234a57f736bb85184b3';FL=load(H/'native-c1-canonical-fun-input-linked-certificate.json',FP);XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';X=load(H/'x0-full-definition-block-v1.json',XP)
reader=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);replay=env['ns']['replay'];done={}
for key,c in parents.items():r,_,_,_=replay(c);done[key]=r
T=[];pool={}
def mk(k,*a):
 key=(k,*a)
 if key not in pool:assert len(T)<20000;pool[key]=len(T);T.append(list(key))
 return pool[key]
def im(c,i,binding=None):
 binding=binding or {};memo={}
 def go(j):
  if j in binding:return binding[j]
  if j in memo:return memo[j]
  z=c['terms'][j]
  if z[0]=='NUM':v=mk(*z)
  else:assert z[0]in('I','R','Q','E');v=mk(z[0],go(z[1]),go(z[2]))
  memo[j]=v;return v
 return go(i)
F=mk('NUM',1);I=lambda a,b:mk('I',a,b);A=lambda a,b:I(I(a,I(b,F)),F)
EXPS={'empty':'canonicalEmptyClass17ToC2WitnessAntecedent','range':'canonicalC1Range23X17Y19ToOldCompositionRange','total':'canonicalC1Total23X17Y19ToOldCompositionTotal','conjunction':'nativeConjunctionMapForC2','logic':'composition','witness':'c1Coordinates_emptySourceHasTypedUCompositionWitnessFixed'}
def native_output(alias,name,args):
 assert name==EXPS[alias];s=done[alias][name];assert len(args)==len(s['parameters'])and not s['guards'];binding=dict(zip(s['parameters'],args))
 for a,b in s['disequalities']:
  aa,bb=T[im(parents[alias],a,binding)],T[im(parents[alias],b,binding)];assert aa[0]==bb[0]=='NUM'and aa[1]!=bb[1]
 return im(parents[alias],s['output'],binding)
# Replay the accepted five-row Fun link through its actual native children.
assert FL['parent_pins']=={'range':PINS['range'],'total':PINS['total'],'adapter':PINS['conjunction']}
ff=[]
for j,r in enumerate(FL['proof']):
 if r['rule']=='CALL':
  alias={'adapter':'conjunction','range':'range','total':'total'}[r['parent']];f=native_output(alias,r['export'],[im(FL,i)for i in r['args']])
 else:
  assert r['rule']=='MP';a,b=r['args'];assert 0<=a<j and 0<=b<j;z=T[ff[a]];assert z[0]=='I'and z[1]==ff[b];f=z[2]
 assert f==im(FL,r['formula']);ff.append(f)
assert FL['endpoint']==4 and len(ff)==5 and ff[-1]==im(FL,FL['output']);FunProof=ff[-1]
CanonEC=im(X,284);CanonFun=im(X,8258);wit=parents['witness'];ECold=im(wit,wit['definitions']['EmptyClass_X11']);Funold=im(wit,wit['definitions']['Fun_f31_X11_Y34']);Hold=im(wit,wit['definitions']['SourcePremise']);assert Hold==A(ECold,Funold)
assert native_output('empty',EXPS['empty'],[])==I(CanonEC,ECold)and FunProof==I(CanonFun,Funold)
wr=done['witness'][EXPS['witness']];wout=im(wit,wr['output']);assert T[wout][0]=='I'and T[wout][1]==Hold;C=T[wout][2];Hcanon=A(CanonEC,CanonFun)
def exbody(i,z):
 q,f=T[i][1:];assert T[i][0]=='I'and f==F and T[q][0]=='Q'and T[T[q][1]]==['NUM',z];a,f=T[T[q][2]][1:];assert f==F;return a
def both(i):
 m,f=T[i][1:];assert T[i][0]=='I'and f==F;a,nb=T[m][1:];b,f=T[nb][1:];assert f==F;return a,b
D27,ex28=both(exbody(C,27));body28=exbody(ex28,28);oldbundle,fg=both(body28);funh,comp=both(fg);assert body28==im(wit,wit['definitions']['Composition_support_body'])and funh==im(wit,wit['definitions']['Fun_h3_X11_Z12'])and comp==im(wit,wit['definitions']['Compose_g32_f31_h3'])
rows=[]
def output(alias,name,args):
 if alias=='fun':assert name=='canonicalC1FunToOldCompositionFun'and not args;return FunProof
 return native_output(alias,name,args)
def call(alias,name,args=()):
 f=output(alias,name,list(args));rows.append({'rule':'CALL','parent':alias,'export':name,'args':list(args),'formula':f});return len(rows)-1
def mp(a,b):
 z=T[rows[a]['formula']];assert z[0]=='I'and z[1]==rows[b]['formula'];rows.append({'rule':'MP','args':[a,b],'formula':z[2]});return len(rows)-1
p=call('conjunction',EXPS['conjunction'],(CanonEC,ECold,CanonFun,Funold));ep=call('empty',EXPS['empty']);p=mp(p,ep);fp=call('fun','canonicalC1FunToOldCompositionFun');p=mp(p,fp)
c=call('logic',EXPS['logic'],(Hcanon,Hold,C));p=mp(c,p);wp=call('witness',EXPS['witness']);p=mp(p,wp);assert p==8 and rows[p]['formula']==I(Hcanon,C)
@lru_cache(None)
def fv(i):
 z=T[i]
 if z[0]=='NUM':assert z[1]==1;return frozenset()
 if z[0]=='R':return frozenset(T[j][1]for j in z[1:])
 if z[0]=='I':return fv(z[1])|fv(z[2])
 assert z[0]=='Q';return fv(z[2])-{T[z[1]][1]}
assert fv(Hcanon)=={1,17,19,23}and fv(C)=={1,17,21,23,25}
pins={**PINS,'fun':FP}
link={'format':'canonical-c1-premise-supplied-witness-linked-native-v1','terms':T,'parent_pins':pins,'proof':rows,'endpoint':8,'output':I(Hcanon,C),'definitions':{'CanonicalEmptyClass17':CanonEC,'CanonicalInputFun23X17Y19':CanonFun,'CanonicalCompositionPremise':Hcanon,'OldCompositionPremise':Hold,'ActualSameWitness27_28':C,'OldOutputFun27X17Z21':funh,'OldOutputCompose25_23_27':comp},'full_x0_sha256':XP,'meaning':'Canonical EmptyClass17 AND canonical Fun8258 now supply the entire actual same Ex27/Ex28 composition witness. Output definitions remain the old permuted ones; no full canonical C1 claim.'}
def check(c):
 assert c['parent_pins']==pins and c['terms']==T and c['definitions']==link['definitions']and c['full_x0_sha256']==XP
 acc=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':f=output(r['parent'],r['export'],r['args'])
  else:
   assert r['rule']=='MP';a,b=r['args'];assert 0<=a<j and 0<=b<j;z=T[acc[a]];assert z[0]=='I'and z[1]==acc[b];f=z[2]
  assert f==r['formula'];acc.append(f)
 assert c['endpoint']==8 and len(acc)==9 and acc[8]==c['output']==I(Hcanon,C)
check(link);neg=[]
def bad(name,edit):
 c=copy.deepcopy(link);edit(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append(name)
 else:raise AssertionError(name)
bad('wrong actual witness pin',lambda c:c['parent_pins'].__setitem__('witness','0'*64))
bad('invented Fun premise',lambda c:c['proof'][3].__setitem__('export','unproved_Fun'))
bad('drop EmptyClass input',lambda c:c['proof'][0]['args'].__setitem__(0,CanonFun))
bad('wrong Fun orientation',lambda c:c['proof'][0]['args'].__setitem__(2,Funold))
bad('wrong composition middle',lambda c:c['proof'][5]['args'].__setitem__(1,Hcanon))
bad('wrong actual witness call',lambda c:c['proof'][7].__setitem__('export','canonical_C1'))
bad('open HYP',lambda c:c['proof'][1].__setitem__('rule','HYP'))
bad('drop entire premise',lambda c:c.__setitem__('output',C))
bad('change shared witness output',lambda c:c['definitions'].__setitem__('ActualSameWitness27_28',im(wit,wit['definitions']['Composition_row_body'])))
for j in (2,4,6,8):bad('self MP '+str(j),lambda c,j=j:c['proof'][j]['args'].__setitem__(0,j))
assert time.monotonic()-START<25
raw=(json.dumps(link,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20
out=H/'native-c1-canonical-premise-supplied-witness-linked-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'CANONICAL_C1_PREMISE_ACTUAL_WITNESS_NATIVE_LINK_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(T),'rows':9,'parent_pins':pins,'negative_controls':neg,'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_free_labels':sorted(fv(Hcanon)),'result_free_labels':sorted(fv(C)),'scope':'Canonical input premise now consumed; output P/U/graph normalization and outer C1 closure remain separate.'}
out=H/'native-c1-canonical-premise-supplied-witness-linked-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
