"""Fifty-four exact native rows pay and lift the selected support Ex4097-to32."""
from pathlib import Path
from functools import lru_cache
import ast,json,hashlib,copy,time
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';start=time.monotonic()
PINS={'transport':'b615f55e2e932e23e2e19fac656129e572ae13c1ca5e98d354b74492f07441d6','target':'91d6aec1465a5f13c2c68340d722a4cf059b8cdd42bbdb27b4e646dc2e1c1b12','source':'d5f13835cac7e34b473e957f9bef68557ff1067f1037d03974c21c35c71125b9','ops':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}
PATHS={k:H/('native-canonical-u-existsupport4097-to32-'+k+'-certificate.json')for k in('transport','target','source')};PATHS['ops']=K/'native-neighborhood-probe-change-certificate.json'
EXPS={'transport':'canonicalExist4097To32ReverseTransport','target':'canonicalExist4097To32OriginalBodyVacuity','source':'canonicalExist4097To32RenamedBodyVacuity'}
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
T=parents['transport'];B=it(T,T['definitions']['OriginalNegatedPayload']);A=it(T,T['definitions']['RenamedNegatedPayload']);OLD=it(T,T['definitions']['OldExist4097']);NEW=it(T,T['definitions']['NewExist32']);W0=it(T,T['definitions']['InputWholeU']);W1=it(T,T['definitions']['OutputWholeU']);DR=it(T,T['definitions']['DrowUnchanged']);DS=it(T,T['definitions']['DsupportUnchanged']);WELL=it(T,T['definitions']['InputWellUnchanged']);PS=it(T,T['definitions']['InputPSUnchanged']);DG=it(T,T['definitions']['GraphDomainUnchanged']);EX0=it(T,T['definitions']['OuterExist31Before']);EX1=it(T,T['definitions']['OuterExist31After'])
for key in('target','source'):
 for name,value in [('OriginalNegatedPayload',B),('RenamedNegatedPayload',A),('OldExist4097',OLD),('NewExist32',NEW),('InputWholeU',W0),('OutputWholeU',W1),('DrowUnchanged',DR),('DsupportUnchanged',DS),('InputWellUnchanged',WELL),('InputPSUnchanged',PS),('GraphDomainUnchanged',DG),('OuterExist31Before',EX0),('OuterExist31After',EX1)]:assert it(parents[key],parents[key]['definitions'][name])==value
U=Q(32,A);V=Q(4097,B);AND=lambda a,b:I(I(a,I(b,F)),F);EX=lambda z,a:I(Q(z,I(a,F)),F)
assert OLD==I(V,F)and NEW==I(U,F)and fv(B)=={1,27,29,31,4097}and fv(A)=={1,27,29,31,32}and sub(B,4097,32)==A
forward_capture_events=list(captures);assert not forward_capture_events
@lru_cache(None)
def uniform(a,x,y):
 t=terms[a]
 if t[0]=='NUM':return N(y)if t[1]==x else a
 return mk(t[0],uniform(t[1],x,y),uniform(t[2],x,y))
@lru_cache(None)
def binder_count(a,z):
 t=terms[a]
 if t[0]in('NUM','R'):return 0
 if t[0]=='I':return binder_count(t[1],z)+binder_count(t[2],z)
 return (terms[t[1]]==['NUM',z])+binder_count(t[2],z)
assert uniform(B,4097,32)!=A and binder_count(A,4097)==binder_count(B,4097)>0
assert EX0==EX(31,AND(DG,OLD))and EX1==EX(31,AND(DG,NEW))
wrap=lambda e:Q(29,I(DR,Q(30,I(DS,I(WELL,I(PS,e))))))
assert W0==wrap(EX0)and W1==wrap(EX1)and fv(W0)==fv(W1)=={1,27}and binder_count(W0,4097)==1+binder_count(W1,4097)
SPIN='234f572a69a89c2bd389bbc6c64834cfdd6dfbc5119cb3b8098a46778118a1f5';sp=load(H/'native-canonical-u-exist26-to31-linked-certificate.json',SPIN);assert W0==it(sp,sp['definitions']['OutputWholeU'])
EQ=mk('E',N(4097),N(32))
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
swap=call('ops','exchange',(EQ,A,B));sw=mp(swap,tr);g1=gen(32,sw)
v=call('target',EXPS['target'],());assert rows[v]['formula']==I(B,Q(32,B));g2=gen(32,v)
spec=call('ops','nativeSpecializationQuantifiedInputs',(N(32),N(4097),A,B));a=mp(spec,g1);special=mp(a,g2);assert rows[special]['formula']==I(Q(32,A),B)
vs=call('source',EXPS['source'],());assert rows[vs]['formula']==I(A,Q(4097,A));g3=gen(32,vs);g4=gen(4097,special)
lift=call('ops','nativeAlphaLiftQuantifiedInputs',(N(32),N(4097),A,B));a=mp(lift,g3);alpha=mp(a,g4);assert len(rows)==15 and rows[alpha]['formula']==I(U,V)
def contra(p):
 l,r=imp(rows[p]['formula']);c=call('ops','composition',(l,r,F));return mp(c,p)
def preserve_guard(p,d):
 l,r=imp(rows[p]['formula']);k=call('ops','k',(I(l,r),d));paid=mp(k,p);ss=call('ops','nativeS',(d,l,r));return mp(ss,paid)
def preserve_all(p,z):
 l,r=imp(rows[p]['formula']);closed=gen(z,p);dist=call('ops','distribution',(l,r,N(z)));return mp(dist,closed)
exist=contra(alpha);assert rows[exist]['formula']==I(OLD,NEW)
payload=contra(preserve_guard(contra(exist),DG));assert rows[payload]['formula']==I(AND(DG,OLD),AND(DG,NEW))
outerexist=contra(preserve_all(contra(payload),31));assert rows[outerexist]['formula']==I(EX0,EX1)
current=outerexist
for guard in (PS,WELL,DS):current=preserve_guard(current,guard)
current=preserve_all(current,30);current=preserve_guard(current,DR);out=preserve_all(current,29)
assert len(rows)==54 and rows[out]['formula']==I(W0,W1)
cert={'format':'exact-canonical-u-existsupport4097-to32-linked-v1','parent_pins':PINS,'terms':terms,'proof':rows,'endpoint':out,'output':rows[out]['formula'],'definitions':{'InputWholeU':W0,'OutputWholeU':W1,'OriginalNegatedPayload':B,'RenamedNegatedPayload':A,'OldExist4097':OLD,'NewExist32':NEW,'OuterExist31Before':EX0,'OuterExist31After':EX1,'GraphDomainUnchanged':DG,'UnchangedDrow':DR,'UnchangedDsupport':DS,'UnchangedInputWell':WELL,'UnchangedInputPS':PS},'graph_alpha_source_sha256':SPIN,'meaning':'Actual reverse universal-alpha, contraposition, graph-domain conjunction and outer Ex31/context lifts. Only the selected support Ex4097 becomes32. Shadowed4097 binders, input PS/Well and all surrounding domains stay literal. No global numeric renaming or canonical C1 U claim.'}
def check(c):
 assert c['parent_pins']==PINS and c['terms']==terms and c['graph_alpha_source_sha256']==SPIN;proved=[];gens=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   assert (r['parent'],r['export'])in {('transport',EXPS['transport']),('target',EXPS['target']),('source',EXPS['source']),('ops','exchange'),('ops','nativeSpecializationQuantifiedInputs'),('ops','nativeAlphaLiftQuantifiedInputs'),('ops','k'),('ops','nativeS'),('ops','distribution'),('ops','composition')};f=formula(r['parent'],r['export'],tuple(r['args']))
  elif r['rule']=='MP':
   p,q=r['args'];assert type(p)is type(q)is int and 0<=p<j and 0<=q<j;left,f=imp(proved[p]);assert left==proved[q]
  else:
   assert r['rule']=='GEN';z,p=r['args'];assert type(p)is int and 0<=p<j and terms[z][0]=='NUM';f=mk('Q',z,proved[p]);gens.append(terms[z][1])
  assert f==r['formula'];proved.append(f)
 assert gens==[32,32,32,4097,31,30,29]and c['endpoint']==53 and len(proved)==54 and c['output']==proved[53]==I(W0,W1)
check(cert);negative=[]
for mode in ('wrong_parent_pin','receipt_import','open_hypothesis','wrong_target','reverse_transport','future_mp','swap_target_vacuity','swap_source_vacuity','wrong_gen0','wrong_gen1','wrong_gen2','wrong_gen3','wrong_gen4','wrong_gen5','wrong_gen6','assume_final_u','omit_target','wrong_alpha_label','change_graph_domain','skip_graph_existential','wrong_contraposition','rename_shadowed_4097'):
 bad=copy.deepcopy(cert)
 if mode=='wrong_parent_pin':bad['parent_pins']['source']='0'*64
 elif mode=='receipt_import':bad['proof'][0]['export']='proof_status_pass'
 elif mode=='open_hypothesis':bad['proof'][0]['rule']='HYP'
 elif mode=='wrong_target':bad['proof'][6]['args'][3]=A
 elif mode=='reverse_transport':bad['proof'][0]['formula']=I(EQ,I(B,A))
 elif mode=='future_mp':bad['proof'][7]['args'][1]=8
 elif mode=='swap_target_vacuity':bad['proof'][4]['formula']=I(A,Q(32,A))
 elif mode=='swap_source_vacuity':bad['proof'][9]['formula']=I(B,Q(4097,B))
 elif mode.startswith('wrong_gen'):
  j=[3,5,10,11,27,44,51][int(mode[-1])];assert bad['proof'][j]['rule']=='GEN';bad['proof'][j]['args'][0]=N(27)
 elif mode=='assume_final_u':bad['output']=W1
 elif mode=='omit_target':bad['proof'][8]['args'][1]=3
 elif mode=='wrong_alpha_label':bad['proof'][12]['args'][0]=N(4097)
 elif mode=='change_graph_domain':bad['proof'][19]['args'][1]=F
 elif mode=='skip_graph_existential':bad['output']=I(OLD,NEW)
 elif mode=='wrong_contraposition':bad['proof'][15]['args'][:2]=[V,U]
 else:bad['proof'][6]['args'][2]=uniform(B,4097,32)
 try:check(bad)
 except(AssertionError,KeyError,IndexError,StopIteration):negative.append(mode)
 else:raise AssertionError(mode)
assert time.monotonic()-start<25;raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
with(H/'native-canonical-u-existsupport4097-to32-linked-certificate.json').open('xb')as f:f.write(raw)
report={'status':'NATIVE_CANONICAL_EXIST_SUPPORT_ALPHA_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'rows':54,'closed_GEN_labels':[32,32,32,4097,31,30,29],'native_parents':native_results,'exact_forward_capture_events':forward_capture_events,'unchanged_shadowed_4097_binder_occurrences':binder_count(A,4097),'whole4097_binder_occurrences_before_after':[binder_count(W0,4097),binder_count(W1,4097)],'uniform_numeric_rename_equals_capture_safe_result':False,'negative_controls':negative,'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Selected canonical support Ex4097-to32 and exact surrounding lifts only; all inner C1 field conversions remain separate.'}
with(H/'native-canonical-u-existsupport4097-to32-linked-generation.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
