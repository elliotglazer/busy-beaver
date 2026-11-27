"""Twenty-two exact native rows pay and lift canonical support Alpha25-to30."""
from pathlib import Path
from functools import lru_cache
import ast,json,hashlib,copy,time
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';start=time.monotonic()
PINS={'transport':'ad6afe5f68d68c1ceb5b908566fd0a3ea686f5ce77738204213b9f1a91359eee','target':'e5869d297597c68e5872e9cf914be2364a711d5ae3a5b2a68009ac4ec3841ae3','source':'e29684087f24398e6200675f13e628557d1be35e46f459286ead10ea0a2d76c5','ops':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}
PATHS={k:H/('native-canonical-u-support25-to30-'+k+'-certificate.json')for k in('transport','target','source')};PATHS['ops']=K/'native-neighborhood-probe-change-certificate.json'
EXPS={'transport':'canonicalUSupport25To30Transport','target':'canonicalUSupport25To30TargetVacuity','source':'canonicalUSupport25To30SourceVacuity'}
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
parents={k:load(PATHS[k],p)for k,p in PINS.items()}
for key in ('transport','target','source'):
 assert parents[key]['templates'][:97]==parents['ops']['templates'];assert parents[key]['terms'][:len(parents['ops']['terms'])]==parents['ops']['terms']
p=M/'check-native-library-q218.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';rb=[]
for st in ast.parse(p.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 rb.append(st)
env={'__file__':str(p)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(p),'exec'),env);replay=env['ns']['replay'];native_results={}
for key,c in parents.items():
 done,sizes,depths,counts=replay(c);assert not counts.get('CODE_ALIAS_R00',0);native_results[key]={'templates':len(done),'pin':PINS[key]}
terms=[];ix={}
def mk(*z):
 if z not in ix:assert len(terms)<50000;ix[z]=len(terms);terms.append(list(z))
 return ix[z]
def it(c,j,params=()):
 mp=dict(params);ts=c['terms']
 @lru_cache(None)
 def go(i):
  if i in mp:return mp[i]
  t=ts[i];return mk(*t)if t[0]in('NUM','VAR')else mk(t[0],go(t[1]),go(t[2]))
 return go(j)
N=lambda n:mk('NUM',n);I=lambda a,b:mk('I',a,b);Q=lambda z,a:mk('Q',N(z),a);F=N(1)
def imp(a):assert terms[a][0]=='I';return terms[a][1:]
@lru_cache(None)
def fv(a):
 t=terms[a]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]=='R':return frozenset(terms[j][1]for j in t[1:])
 if t[0]=='I':return fv(t[1])|fv(t[2])
 assert t[0]=='Q';return fv(t[2])-{terms[t[1]][1]}
@lru_cache(None)
def labs(a):
 t=terms[a]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]=='R':return frozenset(terms[j][1]for j in t[1:])
 if t[0]=='I':return labs(t[1])|labs(t[2])
 assert t[0]=='Q';return labs(t[2])|{terms[t[1]][1]}
captures=[]
@lru_cache(None)
def sub(a,x,y):
 if x not in fv(a):return a
 t=terms[a]
 if t[0]=='R':return mk('R',*(N(y)if terms[j]==['NUM',x]else j for j in t[1:]))
 if t[0]=='I':return I(sub(t[1],x,y),sub(t[2],x,y))
 assert t[0]=='Q';z=terms[t[1]][1];b=t[2];assert z!=x
 if z==y:
  fresh=1+max(labs(b)|{x,y});captures.append([z,fresh,x,y]);b=sub(b,z,fresh);z=fresh
 return Q(z,sub(b,x,y))
T=parents['transport'];A=it(T,T['definitions']['InputBody']);B=it(T,T['definitions']['OutputBody']);U=it(T,T['definitions']['OriginalSupport25Formula']);V=it(T,T['definitions']['Support30Formula']);W0=it(T,T['definitions']['InputWholeU']);W1=it(T,T['definitions']['OutputWholeU']);D=it(T,T['definitions']['OuterDomain'])
for key in('target','source'):
 for name,value in [('InputBody',A),('OutputBody',B),('OriginalSupport25Formula',U),('Support30Formula',V),('InputWholeU',W0),('OutputWholeU',W1),('OuterDomain',D)]:assert it(parents[key],parents[key]['definitions'][name])==value
assert U==Q(25,A)and V==Q(30,B)and fv(A)=={1,25,27,29}and fv(B)=={1,27,29,30}and sub(A,25,30)==B
assert W0==Q(29,I(D,U))and W1==Q(29,I(D,V))and fv(W0)==fv(W1)=={1,27}
SPIN='1fcfc2ada557f5d56bec1204ce456082670a190e44a27f5f0119ec37d6952591';sp=load(H/'native-canonical-u-outer24-to29-linked-certificate.json',SPIN);assert W0==it(sp,sp['definitions']['Outer29IntermediateU'])
EQ=mk('E',N(30),N(25))
def formula(key,name,args):
 c=parents[key];s=next(s for s in c['templates']if s['name']==name);assert len(args)==len(s['parameters']);actual=tuple(zip(s['parameters'],args))
 assert not s['guards']
 for x,y in s['disequalities']:
  xx=it(c,x,actual);yy=it(c,y,actual);assert terms[xx][0]==terms[yy][0]=='NUM'and terms[xx][1]!=terms[yy][1]
 return it(c,s['output'],actual)
rows=[]
def call(key,name,args):
 f=formula(key,name,args);rows.append({'rule':'CALL','parent':key,'export':name,'args':list(args),'formula':f});return len(rows)-1

def mp(p,q):
 a,b=imp(rows[p]['formula']);assert a==rows[q]['formula'];rows.append({'rule':'MP','args':[p,q],'formula':b});return len(rows)-1

def gen(z,j):
 rows.append({'rule':'GEN','args':[N(z),j],'formula':Q(z,rows[j]['formula'])});return len(rows)-1
tr=call('transport',EXPS['transport'],());assert rows[tr]['formula']==I(EQ,I(A,B))
swap=call('ops','exchange',(EQ,A,B));sw=mp(swap,tr);g1=gen(25,sw)
v=call('target',EXPS['target'],());assert rows[v]['formula']==I(B,Q(25,B));g2=gen(25,v)
spec=call('ops','nativeSpecializationQuantifiedInputs',(N(25),N(30),A,B));a=mp(spec,g1);special=mp(a,g2);assert rows[special]['formula']==I(Q(25,A),B)
vs=call('source',EXPS['source'],());assert rows[vs]['formula']==I(A,Q(30,A));g3=gen(25,vs);g4=gen(30,special)
lift=call('ops','nativeAlphaLiftQuantifiedInputs',(N(25),N(30),A,B));a=mp(lift,g3);alpha=mp(a,g4);assert len(rows)==15 and rows[alpha]['formula']==I(U,V)
k=call('ops','k',(I(U,V),D));paid=mp(k,alpha);ss=call('ops','nativeS',(D,U,V));guarded=mp(ss,paid);assert rows[guarded]['formula']==I(I(D,U),I(D,V))
closed=gen(29,guarded);dist=call('ops','distribution',(I(D,U),I(D,V),N(29)));out=mp(dist,closed);assert len(rows)==22 and rows[out]['formula']==I(W0,W1)
cert={'format':'exact-canonical-u-support25-to30-linked-v1','parent_pins':PINS,'terms':terms,'proof':rows,'endpoint':out,'output':rows[out]['formula'],'definitions':{'InputWholeU':W0,'OutputWholeU':W1,'OuterDomainUnchanged':D,'OriginalSupport25Formula':U,'Support30Formula':V,'InputBody':A,'OutputBody':B},'first_alpha_source_sha256':SPIN,'meaning':'Actual forward support Alpha25-to30 lifted through the unchanged outer domain implication and Q29. Three paid finite inputs and22CALL/GEN/MP rows. Domain probe conversions and remaining inner C1 U conversion remain open.'}
def check(c):
 assert c['parent_pins']==PINS and c['terms']==terms and c['first_alpha_source_sha256']==SPIN;proved=[];gens=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   assert (r['parent'],r['export'])in {('transport',EXPS['transport']),('target',EXPS['target']),('source',EXPS['source']),('ops','exchange'),('ops','nativeSpecializationQuantifiedInputs'),('ops','nativeAlphaLiftQuantifiedInputs'),('ops','k'),('ops','nativeS'),('ops','distribution')};f=formula(r['parent'],r['export'],tuple(r['args']))
  elif r['rule']=='MP':
   p,q=r['args'];assert type(p)is type(q)is int and 0<=p<j and 0<=q<j;left,f=imp(proved[p]);assert left==proved[q]
  else:
   assert r['rule']=='GEN';z,p=r['args'];assert type(p)is int and 0<=p<j and terms[z][0]=='NUM';f=mk('Q',z,proved[p]);gens.append(terms[z][1])
  assert f==r['formula'];proved.append(f)
 assert gens==[25,25,25,30,29]and c['endpoint']==21 and len(proved)==22 and c['output']==proved[21]==I(W0,W1)
check(cert);negative=[]
for mode in ('wrong_parent_pin','receipt_import','open_hypothesis','wrong_target','reverse_transport','future_mp','swap_target_vacuity','swap_source_vacuity','wrong_gen0','wrong_gen1','wrong_gen2','wrong_gen3','wrong_gen4','assume_final_u','omit_target','wrong_alpha_label','change_outer_guard','skip_lift'):
 bad=copy.deepcopy(cert)
 if mode=='wrong_parent_pin':bad['parent_pins']['source']='0'*64
 elif mode=='receipt_import':bad['proof'][0]['export']='proof_status_pass'
 elif mode=='open_hypothesis':bad['proof'][0]['rule']='HYP'
 elif mode=='wrong_target':bad['proof'][6]['args'][3]=A
 elif mode=='reverse_transport':bad['proof'][0]['formula']=I(EQ,I(B,A))
 elif mode=='future_mp':bad['proof'][7]['args'][1]=8
 elif mode=='swap_target_vacuity':bad['proof'][4]['formula']=I(A,Q(25,A))
 elif mode=='swap_source_vacuity':bad['proof'][9]['formula']=I(B,Q(30,B))
 elif mode.startswith('wrong_gen'):
  j=[3,5,10,11,19][int(mode[-1])];bad['proof'][j]['args'][0]=N(27)
 elif mode=='assume_final_u':bad['output']=W1
 elif mode=='omit_target':bad['proof'][8]['args'][1]=3
 elif mode=='wrong_alpha_label':bad['proof'][12]['args'][0]=N(30)
 elif mode=='change_outer_guard':bad['proof'][15]['args'][1]=F
 else:bad['output']=I(U,V)
 try:check(bad)
 except(AssertionError,KeyError,IndexError,StopIteration):negative.append(mode)
 else:raise AssertionError(mode)
assert time.monotonic()-start<25;raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
with(H/'native-canonical-u-support25-to30-linked-certificate.json').open('xb')as f:f.write(raw)
report={'status':'NATIVE_CANONICAL_SUPPORT_ALPHA_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'rows':22,'closed_GEN_labels':[25,25,25,30,29],'native_parents':native_results,'exact_capture_events':captures,'negative_controls':negative,'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Paid canonical support25-to30 alpha and surrounding lift only; outer domain and remaining exact inner conversion are unchanged.'}
with(H/'native-canonical-u-support25-to30-linked-generation.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
