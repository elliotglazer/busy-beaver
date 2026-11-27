"""Exact canonical input-P Gamma5 to the current intermediate input-P Gamma5."""
from pathlib import Path
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent
seed=H/'build_native_whole_u_bound_alpha_attempt.py';assert hashlib.sha256(seed.read_bytes()).hexdigest()=='802c1b3274af02d22c49939f1a688fa4475752365d696ccc7c464752ac259ead';exec(compile(seed.read_text().split('SIDE=sys.argv[1]')[0],str(seed),'exec'),globals())
UPIN='ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7';DPIN='d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148';XPIN='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
u=load(H/'native-canonical-u-existsupport4097-to32-linked-certificate.json',UPIN);d=load(H/'native-canonical-u-four-domain-arrows-certificate.json',DPIN);x=load(S/'x0-full-definition-block-v1.json',XPIN)
def impa(a):assert a[0]=='I';return a[1:]
def anda(a):b,f=impa(a);assert f==('F',);a,nb=impa(b);b,f=impa(nb);assert f==('F',);return a,b
def alla(a,z):assert a[:2]==('Q',z);return impa(a[2])
def exa(a,z):b,f=impa(a);assert f==('F',)and b[:2]==('Q',z);b,f=impa(b[2]);assert f==('F',);return anda(b)
def fields(a):
 dr,a=alla(a,29);ds,a=alla(a,30);ws,a=impa(a);ps,a=impa(a);dt,a=exa(a,31);du,a=exa(a,32);wt,a=anda(a);pt,union=anda(a);return [dr,ds,ws,ps,dt,du,wt,pt,union]
OLDU=parse(u,u['definitions']['OutputWholeU']);NEWU=parse(x,9325);old=fields(OLDU);new=fields(NEWU)
assert old==[parse(d,j)for j in d['definitions']['old_fields']]
assert new==[parse(x,j)for j in(723,728,3209,8084,1006,1011,4246,9292,9301)]
def p_parts(a):
 z=a[1];dr,b=alla(a,z);v=b[1];ds,b=alla(b,v);well,b=impa(b);subset,p0=impa(b);return z,v,dr,ds,well,subset,p0
def conjuncts(a):
 out=[]
 for _ in range(10):left,a=anda(a);out.append(left)
 return out+[a]
CANP=new[3];MIDP=old[3];cp=p_parts(CANP);midparts=p_parts(MIDP)
assert CANP==parse(x,8084)and cp[:2]==(31,32)and midparts[:2]==(26,27)
assert cp[-1]==parse(x,8078)and midparts[-1]==parse(d,1836)
COMMON=subst(cp[-1],31,26);assert subst(COMMON,32,27)==COMMON
A=conjuncts(COMMON)[5];B=conjuncts(midparts[-1])[5]
assert conjuncts(cp[-1])[5]==parse(x,7537)and B==parse(d,1295)
assert A==subst(parse(x,7537),31,26)and fv(A)==fv(B)=={1,26}and A!=B
ULTIMATE=B
assert A[:2]==('Q',33)and ULTIMATE[:2]==('Q',28)
first_body=subst(A[2],33,28);guard,rest=impa(first_body);assert rest[:2]==('Q',34)
B=('Q',28,('I',guard,('Q',29,subst(rest[2],34,29))))
assert B!=ULTIMATE and fv(B)=={1,26}
assert guard[0:2]==('Q',34), 'the separate first-parameter domain probe remains bound34'
assert B[2][2][2][1][0:2]==('Q',35), 'the separate second-parameter domain probe remains bound35'

start=time.monotonic();out=None;error=None
try:
 out=align_one(A,B);assert nodes[out][2]==I(enc(A),enc(B))and not nodes[out][3]
except(AssertionError,RecursionError)as e:error={'type':type(e).__name__,'message':str(e),'nodes':len(nodes),'terms':len(terms)}
report={'task':'canonical input-P Gamma5 two-object outer alpha','source_U_pin':UPIN,'field_intake_pin':DPIN,'canonical_X0_pin':XPIN,'obstruction':error,'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-start,'align_steps':dict(steps),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
if out is not None:
 name='canonicalInputPGamma5OuterObjectsTo28_29';added=[export(name,(),out,[list(p)for p in sorted(required(out))])]
 cert={**base,'format':'native-canonical-u-input-p-gamma5-outer-v1','templates':prefix['templates']+added,'roots':[name],'definitions':{'CanonicalCommonGamma5':enc(A),'OuterAlignedGamma5':enc(B),'UltimateIntermediateGamma5':enc(ULTIMATE),'CanonicalOriginalP8084':enc(CANP),'IntermediateOriginalP':enc(MIDP),'CanonicalOriginalP0_8078':enc(cp[-1]),'CanonicalCommonP0':enc(COMMON),'IntermediateP0':enc(midparts[-1]),'IntermediateWholeU':enc(OLDU),'CanonicalC1U9325':enc(NEWU)},'source_U_pin':UPIN,'field_intake_pin':DPIN,'canonical_X0_pin':XPIN,'parent_certificate_sha256':PIN,'meaning':'Actual closed native outer object binder alignment33/34 to28/29 for the sixth clause of entire capture-safe S(canonical input P0_8078,31,26). The full canonical domain, witness and filter body is retained; inner definitions and the ultimate intermediate clause1295 are separate.','authoring_caps':{'terms':50000,'proof_dag_nodes':50000,'elapsed_seconds':25,'serialized_bytes':3145728}}
 p=M/'check-native-library-q218.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';rb=[]
 for st in ast.parse(p.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  rb.append(st)
 env={'__file__':str(p)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(p),'exec'),env);replay=env['ns']['replay']
 expected_defs=copy.deepcopy(cert['definitions'])
 def checked(c):
  assert c['source_U_pin']==UPIN and c['field_intake_pin']==DPIN and c['canonical_X0_pin']==XPIN
  assert c['parent_certificate_sha256']==PIN and c['templates'][:97]==prefix['templates']and c['terms'][:len(prefix['terms'])]==prefix['terms']
  assert c['definitions']==expected_defs and c['roots']==[name]and c['templates'][-1]['output']==I(enc(A),enc(B))
  result=replay(c);assert not result[3].get('CODE_ALIAS_R00',0);return result
 done,sz,dp,ct=checked(cert);raw=(json.dumps(cert,separators=(',',':'))+'\n').encode()
 if len(raw)<3*1048576:
  negative=[]
  for mode in('delete_first_guard','delete_last_guard','open_hypothesis','future_mp','wrong_output','wrong_gen','reverse_output','wrong_source_pin','wrong_source_definition','wrong_target_definition','alter_parent'):
   bad=copy.deepcopy(cert);root=bad['templates'][-1]
   if mode=='delete_first_guard':del root['disequalities'][0]
   elif mode=='delete_last_guard':del root['disequalities'][-1]
   elif mode=='open_hypothesis':root['proof'][0]['rule']='HYP'
   elif mode=='future_mp':
    j=next(j for j,r in enumerate(root['proof'])if r['rule']=='MP');root['proof'][j]['args'][0]=j
   elif mode=='wrong_output':root['output']=enc(NEWU)
   elif mode=='wrong_gen':
    j=next(j for j,r in enumerate(root['proof'])if r['rule']=='GEN');root['proof'][j]['args'][0]=F if root['proof'][j]['args'][0]!=F else ZERO
   elif mode=='reverse_output':root['output']=I(enc(B),enc(A))
   elif mode=='wrong_source_pin':bad['source_U_pin']='0'*64
   elif mode=='wrong_source_definition':bad['definitions']['OuterAlignedGamma5']=enc(A)
   elif mode=='wrong_target_definition':bad['definitions']['CanonicalCommonGamma5']=enc(B)
   else:bad['templates'][0]['output']=F
   try:checked(bad)
   except(AssertionError,KeyError,IndexError):negative.append(mode)
   else:raise AssertionError(('accepted corruption',mode))
  assert time.monotonic()-start<25
  filename='native-canonical-u-input-p-gamma5-outer-certificate.json'
  with(H/filename).open('xb')as f:f.write(raw)
  report.update({'status':'NATIVE_INPUT_P_GAMMA5_OUTER_PASS_PENDING_INDEPENDENT_REVIEW','certificate':filename,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'root_rows':len(added[0]['proof']),'guards':len(added[0]['disequalities']),'negative_controls':negative,'tree_nodes':sz[name],'tree_depth':dp[name],'seconds':time.monotonic()-start})
 else:report.update({'status':'BOUNDED_STOP_ARTIFACT_CAP','proposed_bytes':len(raw),'root_rows':len(added[0]['proof'])})
else:report['status']='BOUNDED_STOP_COMPONENT_UNPROVED'
with(H/'canonical-u-input-p-gamma5-outer-generation.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
