"""Thirty-nine exact native rows pay and lift canonical Ex26-to31."""
from pathlib import Path
from functools import lru_cache
import ast,json,hashlib,copy,time
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';start=time.monotonic()
PINS={'transport':'40d8cd97e4c7b5ecd02ecda15a55a95d48bc31f7bd30a3b27dc176618cab916c','target':'23db739f31a1683ab3715ec5097cd95ea592fbb428ed445ba39e0cbba11d2be3','source':'f103510308f3db18f39440adaf65f5195ef6ca87dab3dcc8a58fd68edc587898','ops':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}
PATHS={k:H/('native-canonical-u-exist26-to31-'+k+'-certificate.json')for k in('transport','target','source')};PATHS['ops']=K/'native-neighborhood-probe-change-certificate.json'
EXPS={'transport':'canonicalExist26To31ReverseTransport','target':'canonicalExist26To31OriginalBodyVacuity','source':'canonicalExist26To31RenamedBodyVacuity'}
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
T=parents['transport'];B=it(T,T['definitions']['OriginalNegatedPayload']);A=it(T,T['definitions']['RenamedNegatedPayload']);OLD=it(T,T['definitions']['OldExist26']);NEW=it(T,T['definitions']['NewExist31']);W0=it(T,T['definitions']['InputWholeU']);W1=it(T,T['definitions']['OutputWholeU']);DR=it(T,T['definitions']['DrowUnchanged']);DS=it(T,T['definitions']['DsupportUnchanged']);WELL=it(T,T['definitions']['InputWellUnchanged']);PS=it(T,T['definitions']['InputPSUnchanged'])
for key in('target','source'):
 for name,value in [('OriginalNegatedPayload',B),('RenamedNegatedPayload',A),('OldExist26',OLD),('NewExist31',NEW),('InputWholeU',W0),('OutputWholeU',W1),('DrowUnchanged',DR),('DsupportUnchanged',DS),('InputWellUnchanged',WELL),('InputPSUnchanged',PS)]:assert it(parents[key],parents[key]['definitions'][name])==value
U=Q(31,A);V=Q(26,B)
assert OLD==I(V,F)and NEW==I(U,F)and fv(B)=={1,26,27,29}and fv(A)=={1,27,29,31}and sub(B,26,31)==A
forward_capture_events=list(captures);inverse_equal=sub(A,31,26)==B;assert not inverse_equal
wrap=lambda e:Q(29,I(DR,Q(30,I(DS,I(WELL,I(PS,e))))))
assert W0==wrap(OLD)and W1==wrap(NEW)and fv(W0)==fv(W1)=={1,27}
SPIN='a653e27d06afca389297f96bb0c46c82e137c77011590fc69530612f8c4a0b39';sp=load(H/'native-canonical-u-support25-to30-linked-certificate.json',SPIN);assert W0==it(sp,sp['definitions']['OutputWholeU'])
EQ=mk('E',N(26),N(31))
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
swap=call('ops','exchange',(EQ,A,B));sw=mp(swap,tr);g1=gen(31,sw)
v=call('target',EXPS['target'],());assert rows[v]['formula']==I(B,Q(31,B));g2=gen(31,v)
spec=call('ops','nativeSpecializationQuantifiedInputs',(N(31),N(26),A,B));a=mp(spec,g1);special=mp(a,g2);assert rows[special]['formula']==I(Q(31,A),B)
vs=call('source',EXPS['source'],());assert rows[vs]['formula']==I(A,Q(26,A));g3=gen(31,vs);g4=gen(26,special)
lift=call('ops','nativeAlphaLiftQuantifiedInputs',(N(31),N(26),A,B));a=mp(lift,g3);alpha=mp(a,g4);assert len(rows)==15 and rows[alpha]['formula']==I(U,V)
contra=call('ops','composition',(U,V,F));exist=mp(contra,alpha);assert rows[exist]['formula']==I(OLD,NEW)
def preserve_guard(p,d):
 l,r=imp(rows[p]['formula']);k=call('ops','k',(I(l,r),d));paid=mp(k,p);ss=call('ops','nativeS',(d,l,r));return mp(ss,paid)
def preserve_all(p,z):
 l,r=imp(rows[p]['formula']);closed=gen(z,p);dist=call('ops','distribution',(l,r,N(z)));return mp(dist,closed)
current=exist
for guard in (PS,WELL,DS):current=preserve_guard(current,guard)
current=preserve_all(current,30);current=preserve_guard(current,DR);out=preserve_all(current,29)
assert len(rows)==39 and rows[out]['formula']==I(W0,W1)
cert={'format':'exact-canonical-u-exist26-to31-linked-v1','parent_pins':PINS,'terms':terms,'proof':rows,'endpoint':out,'output':rows[out]['formula'],'definitions':{'InputWholeU':W0,'OutputWholeU':W1,'OriginalNegatedPayload':B,'RenamedNegatedPayload':A,'OldExist26':OLD,'NewExist31':NEW,'UnchangedDrow':DR,'UnchangedDsupport':DS,'UnchangedInputWell':WELL,'UnchangedInputPS':PS},'support_alpha_source_sha256':SPIN,'meaning':'Actual reverse universal-alpha on the same original/renamed negative payload pair, followed by native contraposition and closed lifts. It pays Ex26-to31 in the exact whole U context. No false inverse substitution, whole-label rename, new rule or canonical C1 U claim.'}
def check(c):
 assert c['parent_pins']==PINS and c['terms']==terms and c['support_alpha_source_sha256']==SPIN;proved=[];gens=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   assert (r['parent'],r['export'])in {('transport',EXPS['transport']),('target',EXPS['target']),('source',EXPS['source']),('ops','exchange'),('ops','nativeSpecializationQuantifiedInputs'),('ops','nativeAlphaLiftQuantifiedInputs'),('ops','k'),('ops','nativeS'),('ops','distribution'),('ops','composition')};f=formula(r['parent'],r['export'],tuple(r['args']))
  elif r['rule']=='MP':
   p,q=r['args'];assert type(p)is type(q)is int and 0<=p<j and 0<=q<j;left,f=imp(proved[p]);assert left==proved[q]
  else:
   assert r['rule']=='GEN';z,p=r['args'];assert type(p)is int and 0<=p<j and terms[z][0]=='NUM';f=mk('Q',z,proved[p]);gens.append(terms[z][1])
  assert f==r['formula'];proved.append(f)
 assert gens==[31,31,31,26,30,29]and c['endpoint']==38 and len(proved)==39 and c['output']==proved[38]==I(W0,W1)
check(cert);negative=[]
for mode in ('wrong_parent_pin','receipt_import','open_hypothesis','wrong_target','reverse_transport','future_mp','swap_target_vacuity','swap_source_vacuity','wrong_gen0','wrong_gen1','wrong_gen2','wrong_gen3','wrong_gen4','wrong_gen5','assume_final_u','omit_target','wrong_alpha_label','change_input_ps','skip_lift','wrong_contraposition','assume_inverse_identity'):
 bad=copy.deepcopy(cert)
 if mode=='wrong_parent_pin':bad['parent_pins']['source']='0'*64
 elif mode=='receipt_import':bad['proof'][0]['export']='proof_status_pass'
 elif mode=='open_hypothesis':bad['proof'][0]['rule']='HYP'
 elif mode=='wrong_target':bad['proof'][6]['args'][3]=A
 elif mode=='reverse_transport':bad['proof'][0]['formula']=I(EQ,I(B,A))
 elif mode=='future_mp':bad['proof'][7]['args'][1]=8
 elif mode=='swap_target_vacuity':bad['proof'][4]['formula']=I(A,Q(31,A))
 elif mode=='swap_source_vacuity':bad['proof'][9]['formula']=I(B,Q(26,B))
 elif mode.startswith('wrong_gen'):
  j=[3,5,10,11,29,36][int(mode[-1])];assert bad['proof'][j]['rule']=='GEN';bad['proof'][j]['args'][0]=N(27)
 elif mode=='assume_final_u':bad['output']=W1
 elif mode=='omit_target':bad['proof'][8]['args'][1]=3
 elif mode=='wrong_alpha_label':bad['proof'][12]['args'][0]=N(26)
 elif mode=='change_input_ps':bad['proof'][17]['args'][1]=F
 elif mode=='skip_lift':bad['output']=I(OLD,NEW)
 elif mode=='wrong_contraposition':bad['proof'][15]['args'][:2]=[V,U]
 else:bad['proof'][6]['args'][3]=sub(A,31,26)
 try:check(bad)
 except(AssertionError,KeyError,IndexError,StopIteration):negative.append(mode)
 else:raise AssertionError(mode)
assert time.monotonic()-start<25;raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
with(H/'native-canonical-u-exist26-to31-linked-certificate.json').open('xb')as f:f.write(raw)
report={'status':'NATIVE_CANONICAL_EXIST_ALPHA_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'rows':39,'closed_GEN_labels':[31,31,31,26,30,29],'native_parents':native_results,'exact_forward_capture_events':forward_capture_events,'inverse_substitution_literal_equal':inverse_equal,'negative_controls':negative,'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Paid canonical Ex26-to31 and exact surrounding lift only; input PS/Well/domains stay literal, remaining C1 inner conversion is open.'}
with(H/'native-canonical-u-exist26-to31-linked-generation.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
