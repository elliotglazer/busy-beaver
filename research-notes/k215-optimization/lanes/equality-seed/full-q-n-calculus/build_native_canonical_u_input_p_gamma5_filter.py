"""Bounded actual full Gamma5 filter comparison, exact coordinate and negation checks."""
from pathlib import Path
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent
seed=H/'build_native_canonical_u_input_p_gamma5_well.py'
assert hashlib.sha256(seed.read_bytes()).hexdigest()=='341a8ba73ce63d8f5fabf4aea32e261344ca396801cf6d311ec0fa13c5805bdf'
# Source reconstruction only. No Well proof is imported as a logical premise.
exec(compile(seed.read_text().split('\nstart=time.monotonic();out=None;error=None')[0],str(seed),'exec'),globals())
WELL_A,WELL_B=A,B;A,B=FILTER_A,FILTER_B
assert fv(A)==fv(B)=={1,26,28,29,30}
def iff_ast(a,b):return aa(('I',a,b),('I',b,a))
def nb_ast(i,j):
 return aa(('Q',4096,iff_ast(('R',i,4096),('R',j,4096))),('Q',4096,iff_ast(('R',4096,i),('R',4096,j))))
def domain_ast(i,k):return ('Q',k,('I',('R',1,k),('R',i,k)))
def filter_shape(a,x,y):
 dx,b=alla(a,x);dy,b=alla(b,y)
 assert dx==domain_ast(x,x+1)and dy==domain_ast(y,y+1)
 lr,rl=anda(b);output,rhs=impa(lr);rhs2,output2=impa(rl);assert (output,rhs)==(output2,rhs2)
 app,excluded=anda(rhs)
 assert fv(output)=={1,30,x,y}and fv(app)=={1,26,x,y}
 assert subst(output,30,26)==app
 assert excluded==('I',aa(nb_ast(x,28),nb_ast(y,29)),('F',))
 return output,app,excluded
SOURCE_FILTER_PARTS=filter_shape(A,37,38);TARGET_FILTER_PARTS=filter_shape(B,32,33)

start=time.monotonic();out=None;error=None
try:
 out=align_one(A,B);assert nodes[out][2]==I(enc(A),enc(B))and not nodes[out][3]
except(AssertionError,RecursionError)as e:error={'type':type(e).__name__,'message':str(e),'nodes':len(nodes),'terms':len(terms)}
report={'task':'canonical Gamma5 full retained filter to exact intermediate filter','source_U_pin':UPIN,'field_intake_pin':DPIN,'canonical_X0_pin':XPIN,'inner_domain_pin':IPIN,'obstruction':error,'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-start,'align_steps':dict(steps),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
if out is not None:
 name='canonicalInputPGamma5RetainedFilterToIntermediateFilter';added=[export(name,(),out,[list(p)for p in sorted(required(out))])]
 cert={**base,'format':'native-canonical-u-input-p-gamma5-filter-v1','templates':prefix['templates']+added,'roots':[name],'definitions':{'RetainedCanonicalFilter':enc(A),'TargetIntermediateFilter':enc(B),'RetainedCanonicalWell':enc(WELL_A),'TargetIntermediateWell':enc(WELL_B),'InputInnerDomainsAlignedGamma5':enc(INNER_A),'UltimateInnerTarget':enc(INNER_B),'CommonCanonicalGamma5':enc(COMMON_G5),'UltimateIntermediateGamma5':enc(ULTIMATE),'IntermediateWholeU':enc(OLDU),'CanonicalC1U9325':enc(NEWU)},'source_U_pin':UPIN,'field_intake_pin':DPIN,'canonical_X0_pin':XPIN,'inner_domain_pin':IPIN,'parent_certificate_sha256':PIN,'meaning':'Actual closed native covariant full Gamma5 filter comparison. Selected member binders37/38 become32/33; both D guards, ordered App(output,x,y), App(source,x,y), and excluded pair NOT(Nb4096(x,28) AND Nb4096(y,29)) remain exact. Whole Gamma5 composition and P/U are separate.','authoring_caps':{'terms':50000,'proof_dag_nodes':50000,'elapsed_seconds':25,'serialized_bytes':3145728}}
 p=M/'check-native-library-q218.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';rb=[]
 for st in ast.parse(p.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  rb.append(st)
 env={'__file__':str(p)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(p),'exec'),env);replay=env['ns']['replay']
 expected_defs=copy.deepcopy(cert['definitions'])
 def checked(c):
  assert c['source_U_pin']==UPIN and c['field_intake_pin']==DPIN and c['canonical_X0_pin']==XPIN and c['inner_domain_pin']==IPIN
  assert c['parent_certificate_sha256']==PIN and c['templates'][:97]==prefix['templates']and c['terms'][:len(prefix['terms'])]==prefix['terms']
  assert c['definitions']==expected_defs and c['roots']==[name]and c['templates'][-1]['output']==I(enc(A),enc(B))
  result=replay(c);assert not result[3].get('CODE_ALIAS_R00',0);return result
 done,sz,dp,ct=checked(cert);raw=(json.dumps(cert,separators=(',',':'))+'\n').encode()
 if len(raw)<3*1048576:
  negative=[]
  for mode in('delete_first_guard','delete_last_guard','open_hypothesis','future_mp','wrong_output','wrong_gen','reverse_output','wrong_source_pin','wrong_source_definition','wrong_target_definition','whole_gamma5_overclaim','wrong_typed_Well','alter_parent'):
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
   elif mode=='wrong_source_definition':bad['definitions']['RetainedCanonicalFilter']=enc(B)
   elif mode=='wrong_target_definition':bad['definitions']['TargetIntermediateFilter']=enc(A)
   elif mode=='whole_gamma5_overclaim':root['output']=I(enc(INNER_A),enc(INNER_B))
   elif mode=='wrong_typed_Well':bad['definitions']['RetainedCanonicalWell']=enc(WELL_B)
   else:bad['templates'][0]['output']=F
   try:checked(bad)
   except(AssertionError,KeyError,IndexError):negative.append(mode)
   else:raise AssertionError(('accepted corruption',mode))
  assert time.monotonic()-start<25
  filename='native-canonical-u-input-p-gamma5-filter-certificate.json'
  with(H/filename).open('xb')as f:f.write(raw)
  report.update({'status':'NATIVE_GAMMA5_FILTER_FIELD_PASS_PENDING_INDEPENDENT_REVIEW','certificate':filename,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'root_rows':len(added[0]['proof']),'guards':len(added[0]['disequalities']),'negative_controls':negative,'tree_nodes':sz[name],'tree_depth':dp[name],'seconds':time.monotonic()-start,'serialized_terms':len(cert['terms']),'authoring_nodes':len(nodes),'authoring_terms':len(terms)})
 else:report.update({'status':'BOUNDED_STOP_ARTIFACT_CAP','proposed_bytes':len(raw),'root_rows':len(added[0]['proof'])})
else:report['status']='BOUNDED_STOP_COMPONENT_UNPROVED'
with(H/'canonical-u-input-p-gamma5-filter-generation.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
