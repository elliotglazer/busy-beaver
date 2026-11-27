"""Nine genuine native rows combine whole-U transport/vacuity into UI."""
from pathlib import Path
from functools import lru_cache
import ast,json,hashlib,copy,time
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';start=time.monotonic()
PINS={'transport':'ccd7deb83985e3f9f06a86d47e996d71449c800063e5379e0f2dcccc7dad4ad0','vacuity':'70d45f46caf167aa5d733594043fb2fe2e546bc4efda3bd89547c9c2b5e3d84d','ops':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}
PATHS={'transport':H/'native-whole-c2-u-conditional-transport22-to27-certificate.json','vacuity':H/'native-whole-c2-u-free27-vacuity22-certificate.json','ops':K/'native-neighborhood-probe-change-certificate.json'}
EXPS={'transport':'c2WholeUImplicationTransport22To27','vacuity':'c2WholeUFree27InstanceVacuity22'}
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
parents={k:load(PATHS[k],p)for k,p in PINS.items()}
for key in ('transport','vacuity'):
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
T=parents['transport'];V=parents['vacuity'];A=it(T,T['definitions']['ExactC2UImplication']);B=it(T,T['definitions']['ExactCaptureSafeFree27Instance'])
assert A==it(V,V['definitions']['ExactC2UImplication'])and B==it(V,V['definitions']['ExactCaptureSafeFree27Instance']);assert fv(A)=={1,22}and fv(B)=={1,27}and sub(A,22,27)==B
UPIN='2b7f0c3c760222d6590cca99f8284b8f69859f609d588a74e342407a16c094bf';u=load(K/'native-whole-c2-u-forward-linked-certificate.json',UPIN);assert A==it(u,u['output'])
src=load(K/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f');w=load(K/'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad');assert A==I(it(w,18676),it(src,13199))
EQ=mk('E',N(27),N(22))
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
swap=call('ops','exchange',(EQ,A,B));sw=mp(swap,tr);g1=gen(22,sw)
v=call('vacuity',EXPS['vacuity'],());assert rows[v]['formula']==I(B,Q(22,B));g2=gen(22,v)
spec=call('ops','nativeSpecializationQuantifiedInputs',(N(22),N(27),A,B));a=mp(spec,g1);out=mp(a,g2);assert len(rows)==9 and rows[out]['formula']==I(Q(22,A),B)
cert={'format':'exact-whole-c2-u-specialization22-to27-linked-v1','parent_pins':PINS,'terms':terms,'proof':rows,'endpoint':out,'output':rows[out]['formula'],'definitions':{'ExactC2UImplication':A,'CaptureSafeFree27Instance':B,'GeneralizedC2UImplication':Q(22,A)},'whole_c2_u_source_sha256':UPIN,'meaning':'Closed native Q22(H)->S(H,22,27) from exact paid transport and target vacuity. The Q22(H) premise is not assumed as a completed theorem: consuming the separately proved H requires actual whole-U replay, closed GEN, and one MP.'}
def check(c):
 assert c['parent_pins']==PINS and c['terms']==terms and c['whole_c2_u_source_sha256']==UPIN;proved=[];gens=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   assert (r['parent'],r['export'])in {('transport',EXPS['transport']),('vacuity',EXPS['vacuity']),('ops','exchange'),('ops','nativeSpecializationQuantifiedInputs')};f=formula(r['parent'],r['export'],tuple(r['args']))
  elif r['rule']=='MP':
   p,q=r['args'];assert type(p)is type(q)is int and 0<=p<j and 0<=q<j;left,f=imp(proved[p]);assert left==proved[q]
  else:
   assert r['rule']=='GEN';z,p=r['args'];assert type(p)is int and 0<=p<j and terms[z][0]=='NUM';f=mk('Q',z,proved[p]);gens.append(terms[z][1])
  assert f==r['formula'];proved.append(f)
 assert gens==[22,22]and c['endpoint']==8 and len(proved)==9 and c['output']==proved[8]==I(Q(22,A),B)
check(cert);negative=[]
for mode in ('wrong_transport_pin','receipt_import','open_hypothesis','wrong_capture_target','reverse_transport','future_mp','swap_vacuity','wrong_gen_first','wrong_gen_second','assume_specialized_output','omit_vacuity','wrong_specialization_label'):
 bad=copy.deepcopy(cert)
 if mode=='wrong_transport_pin':bad['parent_pins']['transport']='0'*64
 elif mode=='receipt_import':bad['proof'][0]['export']='proof_status_pass'
 elif mode=='open_hypothesis':bad['proof'][0]['rule']='HYP'
 elif mode=='wrong_capture_target':bad['proof'][6]['args'][3]=A
 elif mode=='reverse_transport':bad['proof'][0]['formula']=I(EQ,I(B,A))
 elif mode=='future_mp':bad['proof'][7]['args'][1]=8
 elif mode=='swap_vacuity':bad['proof'][4]['formula']=I(A,Q(22,A))
 elif mode=='wrong_gen_first':bad['proof'][3]['args'][0]=N(27)
 elif mode=='wrong_gen_second':bad['proof'][5]['args'][0]=N(27)
 elif mode=='assume_specialized_output':bad['output']=B
 elif mode=='omit_vacuity':bad['proof'][8]['args'][1]=3
 else:bad['proof'][6]['args'][0]=N(27)
 try:check(bad)
 except(AssertionError,KeyError,IndexError,StopIteration):negative.append(mode)
 else:raise AssertionError(mode)
assert time.monotonic()-start<25;raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
with(H/'native-whole-c2-u-specialization22-to27-linked-certificate.json').open('xb')as f:f.write(raw)
report={'status':'NATIVE_SPECIALIZATION_LINK_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'rows':9,'closed_GEN_labels':[22,22],'native_parents':native_results,'exact_capture_events':captures,'negative_controls':negative,'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Exact UI theorem only; actual H proof consumption and C1 bound-alpha remain separate.'}
with(H/'native-whole-c2-u-specialization22-to27-linked-generation.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
