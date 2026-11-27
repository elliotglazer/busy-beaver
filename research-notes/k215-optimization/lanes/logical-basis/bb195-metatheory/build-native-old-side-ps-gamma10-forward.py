"""One exact old-side PS P0 clause: specialized-C2 Gamma10 to C1 Gamma10."""
from pathlib import Path
import ast,copy,hashlib,json,time
from datetime import datetime,timezone
OWN=Path(__file__).resolve().parent;WORK=OWN.parents[2];EP=WORK/'lanes/equality-seed/full-q-n-calculus';KP=WORK/'lanes/k-schema/viable-alternative'
seed=EP/'build_native_whole_u_bound_alpha_attempt.py';SEED='802c1b3274af02d22c49939f1a688fa4475752365d696ccc7c464752ac259ead';assert hashlib.sha256(seed.read_bytes()).hexdigest()==SEED
OWN_SCRIPT=__file__;__file__=str(seed)
exec(compile(seed.read_text().split('SIDE=sys.argv[1]')[0],str(seed),'exec'),globals());__file__=OWN_SCRIPT
SP='aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6';WP='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'
sp=load(EP/'native-whole-c2-u-specialization22-to27-linked-certificate.json',SP);w=load(KP/'native-c1-whole-witness-coordinate-certificate.json',WP)
def sourceops(c):
 tt=c['terms'];f=next(i for i,t in enumerate(tt)if t==['NUM',1])
 def ar(j):assert tt[j][0]=='I';return tt[j][1:]
 def bo(j):a,z=ar(j);assert z==f;a,b=ar(a);b,z=ar(b);assert z==f;return a,b
 def ad(j,z):assert tt[j][0]=='Q'and tt[tt[j][1]]==['NUM',z];return ar(tt[j][2])
 def ex(j,z):q,zf=ar(j);assert zf==f and tt[q][0]=='Q'and tt[tt[q][1]]==['NUM',z];b,zf=ar(tt[q][2]);assert zf==f;return bo(b)
 return ar,bo,ad,ex
si,sb,sa,se=sourceops(sp);wi,wb,wa,we=sourceops(w)
old2,_=si(sp['definitions']['CaptureSafeFree27Instance'])
r=next(s for s in w['templates']if s['name']==w['roots'][0]);_,j=wi(r['output']);_,j=we(j,27);payload,_=we(j,28);_,j=wb(payload);_,j=wb(j);_,j=wb(j);old1,_=wb(j);assert old1==18676
_,j=sa(old2,40);_,j=sa(j,41);_,j=si(j);ps2,_=si(j)
_,j=wa(old1,40);_,j=wa(j,41);_,j=wi(j);ps1,_=wi(j)
assert ps2==1071 and ps1==7436
_,j=sa(ps2,17);_,j=sa(j,20);_,j=si(j);_,p02=si(j)
_,j=wa(ps1,17);_,j=wa(j,21);_,j=wi(j);_,p01=wi(j)
assert p02==1065 and p01==7385
sclauses=[];tclauses=[];j=p02;k=p01
for _ in range(10):a,j=sb(j);b,k=wb(k);sclauses.append(a);tclauses.append(b)
sclauses.append(j);tclauses.append(k);assert sclauses[10]==1035 and tclauses[10]==7355
A=parse(sp,sclauses[10]);B=parse(w,tclauses[10]);assert fv(A)==fv(B)=={1,17}
assert A[:2]==B[:2]==('Q',24)
_,sj=sa(sclauses[10],24);_,sj=sa(sj,25);_,sj=si(sj);_,sj=sa(sj,26);_,sj=sa(sj,27);_,source_witness=si(sj)
_,tj=wa(tclauses[10],24);_,tj=wa(tj,32);_,tj=wi(tj);_,tj=wa(tj,26);_,tj=wa(tj,3);_,target_witness=wi(tj)
start=time.monotonic();steps.clear();failure=None;out=None
try:
 out=align_one(A,B);assert nodes[out][2]==I(enc(A),enc(B))and not nodes[out][3]
except(AssertionError,RecursionError)as err:failure={'type':type(err).__name__,'message':str(err)}
report={'utc':datetime.now(timezone.utc).isoformat(),'source_specialization':SP,'C1_witness':WP,'source_PS':ps2,'target_PS':ps1,'source_P0':p02,'target_P0':p01,'clause_index':10,'source_clause':1035,'target_clause':7355,'source_parameters':[1,17],'source_PS_free_coordinate':40,'terms':len(terms),'nodes':len(nodes),'align_steps':dict(steps),'error':failure,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
if out is not None:
 name='oldSidePSGamma10SpecializedC2ToC1';added=[export(name,(),out,[list(p)for p in sorted(required(out))])]
 cert={**base,'format':'native-old-side-ps-gamma10-forward-v1','templates':prefix['templates']+added,'roots':[name],'source_specialization_sha256':SP,'C1_witness_sha256':WP,'parent_certificate_sha256':PIN,'definitions':{'SourceGamma10':enc(A),'TargetGamma10':enc(B)},'source_positions':{'source_PS':1071,'target_PS':7436,'source_P0':1065,'target_P0':7385,'clause_index':10,'source_clause':1035,'target_clause':7355},'meaning':'Exact eleventh P0 conjunct comparison for old-side specialized-C2 PS to C1 PS at free input row40. Clause itself has free1,17. Actual bound-alpha/implication proof only; no wholeP or U comparison, no new domain/Well/Union conversion, no raw relabel inference.'}
 assert cert['templates'][:97]==prefix['templates']and cert['terms'][:len(prefix['terms'])]==prefix['terms']
 cert['terms']=copy.deepcopy(cert['terms'])
 reader=OWN/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP
 rb=[]
 for st in ast.parse(reader.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  rb.append(st)
 env={'__file__':str(reader)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay'];done,sz,dep,ct=replay(cert);assert not ct.get('CODE_ALIAS_R00',0)
 negative=[]
 for mode in('first_guard','middle_guard','last_guard','open_HYP','self_MP','wrong_GEN','drop_first_parameter_domain','drop_second_parameter_domain','reversed_endpoint','unconditional_clause','whole_PS_overclaim'):
  assert time.monotonic()-start<25
  bad=copy.deepcopy(cert);r=bad['templates'][-1]
  if mode.endswith('_guard'):r['disequalities'].pop({'first_guard':0,'middle_guard':len(r['disequalities'])//2,'last_guard':len(r['disequalities'])-1}[mode])
  elif mode=='open_HYP':r['proof'][0]['rule']='HYP'
  elif mode=='self_MP':
   j=next(j for j,p in enumerate(r['proof'])if p['rule']=='MP');r['proof'][j]['args'][0]=j
  elif mode=='wrong_GEN':next(p for p in r['proof']if p['rule']=='GEN')['args'][0]=num(17)
  elif mode=='drop_first_parameter_domain':r['output']=I(enc(A),enc(('Q',B[1],B[2][2])));bad['terms']=copy.deepcopy(terms)
  elif mode=='drop_second_parameter_domain':
   q=B[2][2];weakened=('Q',B[1],('I',B[2][1],('Q',q[1],q[2][2])));r['output']=I(enc(A),enc(weakened));bad['terms']=copy.deepcopy(terms)
  elif mode=='unconditional_clause':r['output']=cert['definitions']['TargetGamma10']
  elif mode=='reversed_endpoint':r['output']=I(enc(B),enc(A));bad['terms']=copy.deepcopy(terms)
  else:r['output']=I(enc(parse(sp,ps2)),enc(parse(w,ps1)));bad['terms']=copy.deepcopy(terms)
  try:replay(bad)
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(mode)
  else:raise AssertionError(('malformed proof accepted',mode))
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(terms)<=50000 and len(nodes)<=50000 and time.monotonic()-start<25
 p=OWN/'native-old-side-ps-gamma10-forward-certificate.json'
 with p.open('xb')as f:f.write(raw)
 report.update({'status':'FINITE_NATIVE_OLD_SIDE_PS_GAMMA10_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'root_rows':len(added[0]['proof']),'guards':len(added[0]['disequalities']),'tree_nodes':sz[name],'tree_depth':dep[name],'negative_controls':negative,'terms_after_negative_controls':len(terms),'seconds':time.monotonic()-start})
else:report.update({'status':'BOUNDED_STOP_WITHOUT_NATIVE_CERTIFICATE','seconds':time.monotonic()-start})
with(OWN/'native-old-side-ps-gamma10-forward-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))

