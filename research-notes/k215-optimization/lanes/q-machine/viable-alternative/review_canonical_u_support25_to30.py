"""Independent literal-source and native proof audit of support Alpha25->30."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
OWN=Path(__file__).resolve().parent;W=OWN.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';START=time.monotonic()
SOURCE_READER='a9ad7d3ba61218ad9e511dd309eb5830f71431adea5322e2b6b109878fff6412'
p=M/'check-canonical-u-first-alpha24-to29-independent.py';raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==SOURCE_READER
text=raw.decode('utf-8-sig');assert text.count('\nPINS=')==1
e={'__file__':str(p)};exec(compile(text.split('\nPINS=')[0],str(p),'exec'),e)
ts=e['ts'];mk=e['mk'];N=e['N'];I=e['I'];Q=e['Q'];F=e['F'];im=e['imp'];fv=e['fv'];labs=e['labs'];it=e['it'];local=e['local'];load=e['load']
W0=e['V'];assert ts[W0][:2]==('Q',N(29));D,U=im(ts[W0][2]);assert ts[U][:2]==('Q',N(25));A=ts[U][2]
@lru_cache(None)
def subst(j,x,y):
 if x==y or x not in fv(j):return j,Counter()
 t=ts[j]
 if t[0]=='R':return mk('R',*(N(y)if ts[k]==('NUM',x)else k for k in t[1:])),Counter()
 if t[0]=='I':a,ac=subst(t[1],x,y);b,bc=subst(t[2],x,y);return I(a,b),ac+bc
 assert t[0]=='Q';z=ts[t[1]][1]
 if z==x:return j,Counter()
 if z!=y:b,c=subst(t[2],x,y);return Q(z,b),c
 fresh=1+max(labs(t[2])|{x,y});b,bc=subst(t[2],z,fresh);a,ac=subst(b,x,y)
 return Q(fresh,a),bc+ac+Counter({(j,x,y,z,fresh):1})
B,captures=subst(A,25,30);V=Q(30,B);W1=Q(29,I(D,V));EQ=mk('E',N(30),N(25))
R=lambda a,b:mk('R',N(a),N(b))
assert not captures and fv(A)=={1,25,27,29}and fv(B)=={1,27,29,30}
assert fv(W0)==fv(W1)=={1,27}and 30 in labs(A)and 30 not in fv(A)
assert D==Q(25,I(R(1,25),R(29,25)))
da,_=im(A);db,_=im(B)
assert da==Q(26,I(R(1,26),R(25,26)))and db==Q(26,I(R(1,26),R(30,26)))
SP='1fcfc2ada557f5d56bec1204ce456082670a190e44a27f5f0119ec37d6952591'
previous=load(E/'native-canonical-u-outer24-to29-linked-certificate.json',SP)
assert it(previous,previous['definitions']['Outer29IntermediateU'])==W0
canonical=e['e']['X'];assert W1!=it(canonical,9325)
PINS={'transport':'ad6afe5f68d68c1ceb5b908566fd0a3ea686f5ce77738204213b9f1a91359eee','target':'e5869d297597c68e5872e9cf914be2364a711d5ae3a5b2a68009ac4ec3841ae3','source':'e29684087f24398e6200675f13e628557d1be35e46f459286ead10ea0a2d76c5','ops':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}
paths={k:E/f'native-canonical-u-support25-to30-{k}-certificate.json'for k in('transport','target','source')};paths['ops']=K/'native-neighborhood-probe-change-certificate.json'
parents={k:load(paths[k],pin)for k,pin in PINS.items()}
exports={'transport':'canonicalUSupport25To30Transport','target':'canonicalUSupport25To30TargetVacuity','source':'canonicalUSupport25To30SourceVacuity'}
expected={'transport':I(EQ,I(A,B)),'target':I(B,Q(25,B)),'source':I(A,Q(30,A))}
defs={'OriginalSupport25Formula':U,'Support30Formula':V,'InputWholeU':W0,'OutputWholeU':W1,'OuterDomain':D,'InputBody':A,'OutputBody':B}
rp=M/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
ne={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),ne);replay=ne['ns']['replay']
done={};stats={}
for key,c in parents.items():
 assert time.monotonic()-START<25 and len(c['terms'])<=50000
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 assert not any(r['rule']in('HYP','SUBST','CODE_ALIAS_R00','GATE')for s in c['templates']for r in s['proof'])
 if key!='ops':
  assert len(c['templates'])==98 and c['roots']==[exports[key]]and c['templates'][:97]==parents['ops']['templates']and c['terms'][:len(parents['ops']['terms'])]==parents['ops']['terms']
  assert c['parent_certificate_sha256']==PINS['ops']and c['specialization_source_pin']==SP
  assert set(c['definitions'])==set(defs)and{k:it(c,v)for k,v in c['definitions'].items()}==defs
  root=c['templates'][-1];assert not root['parameters']and not root['guards']and it(c,root['output'])==expected[key]
  assert len(root['proof'])=={'transport':52,'target':10091,'source':27615}[key]
  assert len(root['disequalities'])=={'transport':6,'target':21,'source':54}[key]
  for a,b in root['disequalities']:assert c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]
 d,sz,dp,cnt=replay(c);assert not cnt.get('CODE_ALIAS_R00',0);done[key]=d
 stats[key]={'sha256':PINS[key],'templates':len(d),'terms':len(c['terms']),'root_rows':len(c['templates'][-1]['proof']),'root_disequalities':len(c['templates'][-1]['disequalities'])}
def call(alias,name,args):
 assert alias in parents and name in done[alias];s=done[alias][name]
 assert not s['guards']and len(args)==len(s['parameters']);binding=tuple(zip(s['parameters'],args))
 for a,b in s['disequalities']:
  x,y=ts[it(parents[alias],a,binding)],ts[it(parents[alias],b,binding)];assert x[0]==y[0]=='NUM'and x[1]!=y[1]
 return it(parents[alias],s['output'],binding)
required=[('transport',exports['transport'],()),('ops','exchange',(EQ,A,B)),('target',exports['target'],()),('ops','nativeSpecializationQuantifiedInputs',(N(25),N(30),A,B)),('source',exports['source'],()),('ops','nativeAlphaLiftQuantifiedInputs',(N(25),N(30),A,B)),('ops','k',(I(U,V),D)),('ops','nativeS',(D,U,V)),('ops','distribution',(I(D,U),I(D,V),N(29)))]
PIN='a653e27d06afca389297f96bb0c46c82e137c77011590fc69530612f8c4a0b39';C=load(E/'native-canonical-u-support25-to30-linked-certificate.json',PIN)
expecteddefs={'InputWholeU':W0,'OutputWholeU':W1,'OuterDomainUnchanged':D,'OriginalSupport25Formula':U,'Support30Formula':V,'InputBody':A,'OutputBody':B}
def check(c):
 assert c['format']=='exact-canonical-u-support25-to30-linked-v1'and c['parent_pins']==PINS and c['first_alpha_source_sha256']==SP
 cm=local(c);assert set(c['definitions'])==set(expecteddefs)and{k:cm[v]for k,v in c['definitions'].items()}==expecteddefs
 out=[];gens=[];calls=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   assert set(r)=={'rule','parent','export','args','formula'}
   args=tuple(cm[k]for k in r['args']);f=call(r['parent'],r['export'],args);calls.append((r['parent'],r['export'],args))
  elif r['rule']=='MP':
   assert set(r)=={'rule','args','formula'}and len(r['args'])==2;a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j
   x,f=im(out[a]);assert x==out[b]
  else:
   assert r['rule']=='GEN'and set(r)=={'rule','args','formula'}and len(r['args'])==2;z,a=r['args'];assert type(a)is int and 0<=a<j and ts[cm[z]][0]=='NUM'
   f=mk('Q',cm[z],out[a]);gens.append((j,ts[cm[z]][1]))
  assert f==cm[r['formula']];out.append(f)
 assert len(out)==22 and c['endpoint']==21 and out[-1]==cm[c['output']]==I(W0,W1)
 assert calls==required and gens==[(3,25),(5,25),(10,25),(11,30),(19,29)]
 assert out[0]==expected['transport']and out[4]==expected['target']and out[9]==expected['source']
 assert out[2]==I(A,I(EQ,B))and out[8]==I(U,B)and out[14]==I(U,V)and out[18]==I(I(D,U),I(D,V))
 return out
out=check(C);negative=[]
def put(c,j):
 tt=c['terms'];ix={tuple(t):k for k,t in enumerate(tt)}
 @lru_cache(None)
 def add(v):
  t=ts[v];x=t if t[0]=='NUM'else(t[0],add(t[1]),add(t[2]))
  if x not in ix:ix[x]=len(tt);tt.append(list(x))
  return ix[x]
 return add(j)
def wrong(c,f):c['output']=put(c,f);c['proof'][-1]['formula']=c['output']
def reject(name,change):
 assert time.monotonic()-START<25;c=copy.deepcopy(C);change(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('corruption accepted',name))
for j in(3,5,10,11,19):
 reject('wrong GEN '+str(j),lambda c,j=j:c['proof'][j]['args'].__setitem__(0,put(c,N(27))))
reject('changed separate domain binder',lambda c:wrong(c,I(W0,Q(29,I(Q(30,I(R(1,30),R(29,30))),V)))))
reject('domain probe prematurely changed to30',lambda c:c['definitions'].__setitem__('OuterDomainUnchanged',put(c,Q(30,I(R(1,30),R(29,30))))))
reject('canonical C1 U overclaim',lambda c:wrong(c,I(W0,it(canonical,9325))))
reject('missing preceding alpha input',lambda c:wrong(c,I(e['U'],W1)))
reject('unconditional target',lambda c:wrong(c,W1))
reject('reversed alpha',lambda c:wrong(c,I(W1,W0)))
reject('only inner alpha',lambda c:wrong(c,I(U,V)))
reject('transport reversed',lambda c:c['proof'][0].__setitem__('formula',put(c,I(EQ,I(B,A)))))
reject('source vacuity replaced by target',lambda c:c['proof'][9].__setitem__('formula',put(c,expected['target'])))
reject('target vacuity replaced by source',lambda c:c['proof'][4].__setitem__('formula',put(c,expected['source'])))
reject('implicit transport hypothesis',lambda c:c['proof'][0].__setitem__('rule','HYP'))
reject('receipt import',lambda c:c['proof'][0].__setitem__('rule','IMPORT_REVIEW_PASS'))
reject('unpaid raw alpha',lambda c:c['proof'][14].__setitem__('rule','ALPHA'))
reject('self MP',lambda c:c['proof'][7]['args'].__setitem__(0,7))
reject('forward GEN',lambda c:c['proof'][3]['args'].__setitem__(1,21))
reject('wrong E orientation',lambda c:c['proof'][1]['args'].__setitem__(0,put(c,mk('E',N(25),N(30)))))
reject('wrong distribution argument order',lambda c:c['proof'][20]['args'].reverse())
reject('forged source parent',lambda c:c['parent_pins'].__setitem__('source','0'*64))
# Independent native guard controls remove actual finite proof preconditions.
for key in('transport','target','source'):
 c=copy.deepcopy(parents[key]);del c['templates'][-1]['disequalities'][0]
 try:replay(c)
 except(AssertionError,KeyError,IndexError):negative.append('native '+key+' missing actual numeric guard')
 else:raise AssertionError(('missing guard accepted',key))
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_CANONICAL_U_SUPPORT25_TO30_PASS','certificate_sha256':PIN,'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_reader_sha256':SOURCE_READER,'first_alpha_source_sha256':SP,'literal_full_X0_sha256':e['e']['XP'],'native_reader_sha256':RP,'new_parent_stats':stats,'rows':22,'closed_GEN_labels':[25,25,25,30,29],'exact_source_FV':[1,25,27,29],'exact_target_FV':[1,27,29,30],'whole_FV':[1,27],'new_capture_events':[],'unchanged_outer_domain':'Q25(R(1,25) -> R(29,25))','retained_support_domain_probe':26,'negative_controls':negative,'seconds':time.monotonic()-START,'source_review_conditions':[],'required_corrections':[],'scope':'One exact paid support alpha25->30 and its Q29/domain lift. Prior source captures retained; no canonical C1 U9325, fullC1/X0, global arithmetic bound or kernel claim.'}
with(OWN/'canonical-u-support25-to30-independent-check.json').open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps(report,indent=2))
