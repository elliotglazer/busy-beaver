"""Fifteen exact native rows pay first canonical U Alpha24-to29."""
from pathlib import Path
from functools import lru_cache
import ast,json,hashlib,copy,time
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';start=time.monotonic()
PINS={'transport':'d3d17c7748933f34cbed8756c28ce07b124c924495e6d7ccbfea932ec90d7180','target':'126466fdc51576f14951d80dab4b50b1366ce7986590e909c55c2046fbb5d78d','source':'b57aa4f1c00bbca6d3e83f67650fdca3250b5827a489b2400bae183fe141cb91','ops':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}
PATHS={k:H/('native-canonical-u-outer24-to29-'+k+'-certificate.json')for k in('transport','target','source')};PATHS['ops']=K/'native-neighborhood-probe-change-certificate.json'
EXPS={'transport':'canonicalUOuter24To29Transport','target':'canonicalUOuter24To29TargetVacuity','source':'canonicalUOuter24To29SourceVacuity'}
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
T=parents['transport'];A=it(T,T['definitions']['InputBody']);B=it(T,T['definitions']['OutputBody']);U=it(T,T['definitions']['OriginalSpecializedCanonicalU']);V=it(T,T['definitions']['Outer29IntermediateU'])
for key in('target','source'):
 assert A==it(parents[key],parents[key]['definitions']['InputBody'])and B==it(parents[key],parents[key]['definitions']['OutputBody'])
 assert U==it(parents[key],parents[key]['definitions']['OriginalSpecializedCanonicalU'])and V==it(parents[key],parents[key]['definitions']['Outer29IntermediateU'])
assert U==Q(24,A)and V==Q(29,B)and fv(A)=={1,24,27}and fv(B)=={1,27,29}and sub(A,24,29)==B
SPIN='aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6';sp=load(H/'native-whole-c2-u-specialization22-to27-linked-certificate.json',SPIN);_,canonical=imp(it(sp,sp['definitions']['CaptureSafeFree27Instance']));assert canonical==U
EQ=mk('E',N(29),N(24))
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
swap=call('ops','exchange',(EQ,A,B));sw=mp(swap,tr);g1=gen(24,sw)
v=call('target',EXPS['target'],());assert rows[v]['formula']==I(B,Q(24,B));g2=gen(24,v)
spec=call('ops','nativeSpecializationQuantifiedInputs',(N(24),N(29),A,B));a=mp(spec,g1);special=mp(a,g2);assert rows[special]['formula']==I(Q(24,A),B)
vs=call('source',EXPS['source'],());assert rows[vs]['formula']==I(A,Q(29,A));g3=gen(24,vs);g4=gen(29,special)
lift=call('ops','nativeAlphaLiftQuantifiedInputs',(N(24),N(29),A,B));a=mp(lift,g3);out=mp(a,g4);assert len(rows)==15 and rows[out]['formula']==I(U,V)
cert={'format':'exact-canonical-u-outer24-to29-linked-v1','parent_pins':PINS,'terms':terms,'proof':rows,'endpoint':out,'output':rows[out]['formula'],'definitions':{'OriginalSpecializedCanonicalU':U,'Outer29IntermediateU':V,'InputBody':A,'OutputBody':B},'specialization_source_sha256':SPIN,'meaning':'Actual forward bound-alpha Q24(A)->Q29(S(A,24,29)), for the exact specialized canonical U. Three paid finite inputs and15CALL/GEN/MP rows. Inner binders and the complete C1 U conversion remain open.'}
def check(c):
 assert c['parent_pins']==PINS and c['terms']==terms and c['specialization_source_sha256']==SPIN;proved=[];gens=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   assert (r['parent'],r['export'])in {('transport',EXPS['transport']),('target',EXPS['target']),('source',EXPS['source']),('ops','exchange'),('ops','nativeSpecializationQuantifiedInputs'),('ops','nativeAlphaLiftQuantifiedInputs')};f=formula(r['parent'],r['export'],tuple(r['args']))
  elif r['rule']=='MP':
   p,q=r['args'];assert type(p)is type(q)is int and 0<=p<j and 0<=q<j;left,f=imp(proved[p]);assert left==proved[q]
  else:
   assert r['rule']=='GEN';z,p=r['args'];assert type(p)is int and 0<=p<j and terms[z][0]=='NUM';f=mk('Q',z,proved[p]);gens.append(terms[z][1])
  assert f==r['formula'];proved.append(f)
 assert gens==[24,24,24,29]and c['endpoint']==14 and len(proved)==15 and c['output']==proved[14]==I(U,V)
check(cert);negative=[]
for mode in ('wrong_parent_pin','receipt_import','open_hypothesis','wrong_capture_target','reverse_transport','future_mp','swap_target_vacuity','swap_source_vacuity','wrong_gen0','wrong_gen1','wrong_gen2','wrong_gen3','assume_final_u','omit_target','wrong_alpha_label'):
 bad=copy.deepcopy(cert)
 if mode=='wrong_parent_pin':bad['parent_pins']['source']='0'*64
 elif mode=='receipt_import':bad['proof'][0]['export']='proof_status_pass'
 elif mode=='open_hypothesis':bad['proof'][0]['rule']='HYP'
 elif mode=='wrong_capture_target':bad['proof'][6]['args'][3]=A
 elif mode=='reverse_transport':bad['proof'][0]['formula']=I(EQ,I(B,A))
 elif mode=='future_mp':bad['proof'][7]['args'][1]=8
 elif mode=='swap_target_vacuity':bad['proof'][4]['formula']=I(A,Q(24,A))
 elif mode=='swap_source_vacuity':bad['proof'][9]['formula']=I(B,Q(29,B))
 elif mode.startswith('wrong_gen'):
  j=[3,5,10,11][int(mode[-1])];bad['proof'][j]['args'][0]=N(27)
 elif mode=='assume_final_u':bad['output']=V
 elif mode=='omit_target':bad['proof'][8]['args'][1]=3
 else:bad['proof'][12]['args'][0]=N(29)
 try:check(bad)
 except(AssertionError,KeyError,IndexError,StopIteration):negative.append(mode)
 else:raise AssertionError(mode)
assert time.monotonic()-start<25;raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
with(H/'native-canonical-u-outer24-to29-linked-certificate.json').open('xb')as f:f.write(raw)
report={'status':'NATIVE_FIRST_CANONICAL_ALPHA_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'rows':15,'closed_GEN_labels':[24,24,24,29],'native_parents':native_results,'exact_capture_events':captures,'negative_controls':negative,'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'First paid canonical U outer24-to29 alpha only; remaining exact inner conversion is open.'}
with(H/'native-canonical-u-outer24-to29-linked-generation.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
