"""Exact canonical-inputP Gamma5 Well field; actual native alpha, no whole-Gamma5 claim."""
from pathlib import Path
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent
seed=H/'build_native_canonical_u_input_p_gamma5_outer.py'
assert hashlib.sha256(seed.read_bytes()).hexdigest()=='b0d0d563f1859a16d02c91278b51c6a9fdec601ad69f34e8fb83bddfc5c84fca'
# Initialization and exact whole-source extraction only, before any authoring.
exec(compile(seed.read_text().split('\nstart=time.monotonic();out=None;error=None')[0],str(seed),'exec'),globals())
COMMON_G5=A;OUTER_G5=B
_,r=alla(OUTER_G5,28);_,r=alla(r,29)
_,r=exa(r,35);_,r=exa(r,36);source_well0,source_filter0=anda(r)
expected_source_well=subst(subst(source_well0,35,30),36,31)
expected_source_filter=subst(subst(source_filter0,35,30),36,31)
_,r=alla(ULTIMATE,28);_,INNER_B=alla(r,29)
target_dr,r=exa(INNER_B,30);target_ds,r=exa(r,31);expected_target_well,expected_target_filter=anda(r)
IPIN='0a8a8092e79c9e514aba4be2db2b16a768ccac109b3105553a27976b3cacce31'
inner=load(H/'native-canonical-u-input-p-gamma5-inner-domain-prefix-certificate.json',IPIN)
INNER_A=parse(inner,inner['definitions']['OutputInnerDomainsAlignedGamma5'])
assert INNER_B==parse(inner,inner['definitions']['UltimateInnerTarget'])
source_dr,r=exa(INNER_A,30);source_ds,tail=exa(r,31);A,FILTER_A=anda(tail)
B,FILTER_B=expected_target_well,expected_target_filter
assert source_dr==target_dr and source_ds==target_ds
assert tail==parse(inner,inner['definitions']['CanonicalWellFilterRetained'])
assert aa(B,FILTER_B)==parse(inner,inner['definitions']['UltimateWellFilterUnproved'])
assert A==expected_source_well and FILTER_A==expected_source_filter
assert A!=B and FILTER_A!=FILTER_B and fv(A)==fv(B)=={1,30,31}
assert fv(INNER_A)==fv(INNER_B)=={1,26,28,29}

start=time.monotonic();out=None;error=None
try:
 out=align_one(A,B);assert nodes[out][2]==I(enc(A),enc(B))and not nodes[out][3]
except(AssertionError,RecursionError)as e:error={'type':type(e).__name__,'message':str(e),'nodes':len(nodes),'terms':len(terms)}
report={'task':'canonical Gamma5 retained Well30/31 to exact intermediate Well30/31','source_U_pin':UPIN,'field_intake_pin':DPIN,'canonical_X0_pin':XPIN,'inner_domain_pin':IPIN,'obstruction':error,'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-start,'align_steps':dict(steps),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
if out is not None:
 name='canonicalInputPGamma5RetainedWellToIntermediateWell';added=[export(name,(),out,[list(p)for p in sorted(required(out))])]
 cert={**base,'format':'native-canonical-u-input-p-gamma5-well-v1','templates':prefix['templates']+added,'roots':[name],'definitions':{'RetainedCanonicalWell':enc(A),'TargetIntermediateWell':enc(B),'CanonicalFilterRetained':enc(FILTER_A),'TargetFilterUnproved':enc(FILTER_B),'InputInnerDomainsAlignedGamma5':enc(INNER_A),'UltimateInnerTarget':enc(INNER_B),'CommonCanonicalGamma5':enc(COMMON_G5),'UltimateIntermediateGamma5':enc(ULTIMATE),'IntermediateWholeU':enc(OLDU),'CanonicalC1U9325':enc(NEWU)},'source_U_pin':UPIN,'field_intake_pin':DPIN,'canonical_X0_pin':XPIN,'inner_domain_pin':IPIN,'parent_certificate_sha256':PIN,'meaning':'Actual closed native covariant Well30/31 field of canonical-inputP Gamma5, after exact witness/domain alignment. Both formulas recovered from whole source P0 Gamma5. The filter, whole Gamma5 and P/U are separate; no receipt or syntax equality used as a proof rule.','authoring_caps':{'terms':50000,'proof_dag_nodes':50000,'elapsed_seconds':25,'serialized_bytes':3145728}}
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
  for mode in('delete_first_guard','delete_last_guard','open_hypothesis','future_mp','wrong_output','wrong_gen','reverse_output','wrong_source_pin','wrong_source_definition','wrong_target_definition','whole_gamma5_overclaim','wrong_typed_filter','alter_parent'):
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
   elif mode=='wrong_source_definition':bad['definitions']['RetainedCanonicalWell']=enc(B)
   elif mode=='wrong_target_definition':bad['definitions']['TargetIntermediateWell']=enc(A)
   elif mode=='whole_gamma5_overclaim':root['output']=I(enc(INNER_A),enc(INNER_B))
   elif mode=='wrong_typed_filter':bad['definitions']['CanonicalFilterRetained']=enc(FILTER_B)
   else:bad['templates'][0]['output']=F
   try:checked(bad)
   except(AssertionError,KeyError,IndexError):negative.append(mode)
   else:raise AssertionError(('accepted corruption',mode))
  assert time.monotonic()-start<25
  filename='native-canonical-u-input-p-gamma5-well-certificate.json'
  with(H/filename).open('xb')as f:f.write(raw)
  report.update({'status':'NATIVE_GAMMA5_WELL_FIELD_PASS_PENDING_INDEPENDENT_REVIEW','certificate':filename,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'root_rows':len(added[0]['proof']),'guards':len(added[0]['disequalities']),'negative_controls':negative,'tree_nodes':sz[name],'tree_depth':dp[name],'seconds':time.monotonic()-start,'serialized_terms':len(cert['terms']),'authoring_nodes':len(nodes),'authoring_terms':len(terms)})
 else:report.update({'status':'BOUNDED_STOP_ARTIFACT_CAP','proposed_bytes':len(raw),'root_rows':len(added[0]['proof'])})
else:report['status']='BOUNDED_STOP_COMPONENT_UNPROVED'
with(H/'canonical-u-input-p-gamma5-well-generation.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
