"""One native input-Well arrow shared by exact current canonical Gamma0/Gamma1."""
from pathlib import Path
import ast,copy,json,hashlib,time
TOTAL_START=time.monotonic();H=Path(__file__).resolve().parent
GEN=H/'canonical-u-input-p-gamma01-parameter-well-generation.json'
OUT=H/'native-canonical-u-input-p-gamma01-parameter-well-certificate.json'
assert not GEN.exists()and not OUT.exists()
seed=H/'build_native_canonical_u_input_p_gamma5_outer.py'
assert hashlib.sha256(seed.read_bytes()).hexdigest()=='b0d0d563f1859a16d02c91278b51c6a9fdec601ad69f34e8fb83bddfc5c84fca'
# Exact setup and whole-U/P source extraction only; no Gamma5 proof generation.
exec(compile(seed.read_text().split('\nstart=time.monotonic();out=None;error=None')[0],str(seed),'exec'),globals())
start=TOTAL_START
for c in(base,u,d,x):assert len(c['terms'])<50000
for p in(S/'native-neighborhood-probe-change-certificate.json',H/'native-canonical-u-existsupport4097-to32-linked-certificate.json',H/'native-canonical-u-four-domain-arrows-certificate.json',S/'x0-full-definition-block-v1.json'):assert p.stat().st_size<3*1048576
IPIN='a0e3fad7dd2ec7f5bff5d6b370597bc290d7f5eb5609fcbf691d147ebe01107d'
intake=load(H/'canonical-input-p-p0-source-intake.json',IPIN)
assert len(intake['terms'])<50000
CG=[conjuncts(COMMON)[i]for i in(0,1)];TG=[conjuncts(midparts[-1])[i]for i in(0,1)]
assert CG==[subst(parse(x,i),31,26)for i in(7146,7178)]
assert TG==[parse(d,i)for i in(793,825)]

def prefix_aligned(g):
 assert g[:2]==('Q',33)
 dd,b=impa(subst(g[2],33,28));assert b[:2]==('Q',34)
 return ('Q',28,('I',dd,('Q',29,subst(b[2],34,29))))

def parameter_well(g):
 _,g=alla(g,28);_,g=alla(g,29);return impa(g)[0]
PG=list(map(prefix_aligned,CG))
A=parameter_well(TG[0]);B=parameter_well(PG[0])
assert A==parameter_well(TG[1])and B==parameter_well(PG[1])
assert A==parse(d,542)
assert B==subst(subst(parse(x,5288),33,28),34,29)
assert fv(A)==fv(B)=={1,28,29}and A!=B
next_field=intake['next_candidate']['field_interfaces'][0]['input_well_needed']
assert A==parse(intake,next_field['antecedent']['node'])and B==parse(intake,next_field['consequent']['node'])
assert len(intake['next_candidate']['parameter_well_source_only_alpha_inventory']['observed_capture_events'])==1
ce=intake['next_candidate']['parameter_well_source_only_alpha_inventory']['observed_capture_events'][0]
assert ce['captured_binder']==35 and ce['fresh']==4097
# The previous common-P0 substitution is syntax intake; this actual proof starts at A.
report={'task':'shared current canonical Gamma0/Gamma1 contravariant parameter-Well','status':'STARTED','source_U_pin':UPIN,'field_intake_pin':DPIN,'canonical_X0_pin':XPIN,'source_intake_pin':IPIN,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
try:
 out=align_one(A,B);assert nodes[out][2]==I(enc(A),enc(B))and not nodes[out][3]
 assert len(terms)<50000 and len(nodes)<50000 and time.monotonic()-TOTAL_START<23
 capture_entries=[q for q in trace if q['kind']=='T'and q['formula'][0]=='Q'and q['formula'][1]==35 and q['args'][1]==35 and q['args'][0]in fv(q['formula'])]
 alpha_entries=[q for q in trace if q['kind']=='Alpha'and tuple(q['args'])==(35,4097)]
 assert capture_entries and alpha_entries and branches['T_capture']>0
 name='canonicalInputPGamma01IntermediateParameterWellToRetainedCanonical'
 added=export(name,(),out,[list(p)for p in sorted(required(out))])
 defs={'InputIntermediateWell542':enc(A),'OutputRetainedCanonicalWell':enc(B),'OriginalCanonicalWell5288':enc(parse(x,5288)),'CommonGamma0':enc(CG[0]),'CommonGamma1':enc(CG[1]),'ParameterAlignedGamma0':enc(PG[0]),'ParameterAlignedGamma1':enc(PG[1]),'TargetGamma0_793':enc(TG[0]),'TargetGamma1_825':enc(TG[1]),'CanonicalCommonP0':enc(COMMON),'IntermediateP0':enc(midparts[-1]),'CanonicalInputP8084':enc(CANP),'IntermediateInputP':enc(MIDP),'IntermediateWholeU':enc(OLDU),'CanonicalC1U9325':enc(NEWU)}
 cert={**base,'format':'native-canonical-u-input-p-gamma01-parameter-well-v1','templates':prefix['templates']+[added],'roots':[name],'definitions':defs,'source_U_pin':UPIN,'field_intake_pin':DPIN,'canonical_X0_pin':XPIN,'source_intake_pin':IPIN,'parent_certificate_sha256':PIN,'source_positions':{'current_parameter_Well':542,'canonical_parameter_Well':5288,'canonical_common_clause_originals':[7146,7178],'current_clauses':[793,825],'whole_common_substitution':[31,26],'selected_parameter_reconstruction':[[33,28],[34,29]]},'meaning':'Exact closed native contravariant parameter-Well arrow shared by current canonical input-P Gamma0 and Gamma1. All full Well definitions retained. Paid Alpha/Transport handles internal35 to4097 capture. The selected whole-clause parameter alignment is only an endpoint definition here; no complete Gamma0/Gamma1/P0/P/U proof is claimed.','authoring_caps':{'terms':50000,'proof_dag_nodes':50000,'total_local_seconds':25,'serialized_bytes':3145728}}
 assert len(cert['terms'])<50000
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
 with OUT.open('xb')as f:f.write(raw)
 saved=json.loads(OUT.read_text());assert saved==json.loads(raw)
 p=M/'check-native-library-q218.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
 rb=[]
 for st in ast.parse(p.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  rb.append(st)
 env={'__file__':str(p)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(p),'exec'),env);replay=env['ns']['replay']
 expected_defs=copy.deepcopy(defs);expected_pos=copy.deepcopy(cert['source_positions']);endpoint=I(enc(A),enc(B))
 def checked(c):
  assert time.monotonic()-TOTAL_START<24
  assert c['format']==cert['format']and c['roots']==[name]and c['definitions']==expected_defs and c['source_positions']==expected_pos
  assert c['source_U_pin']==UPIN and c['field_intake_pin']==DPIN and c['canonical_X0_pin']==XPIN and c['source_intake_pin']==IPIN
  assert c['parent_certificate_sha256']==PIN and c['templates'][:97]==prefix['templates']and c['terms'][:len(prefix['terms'])]==prefix['terms']
  assert c['templates'][-1]['output']==endpoint
  result=replay(c);assert not result[3].get('CODE_ALIAS_R00',0);return result
 done,sz,dp,ct=checked(saved);negative=[]
 def reject(label,edit,direct=False):
  assert time.monotonic()-TOTAL_START<22
  bad=copy.deepcopy(saved);edit(bad)
  try:(replay if direct else checked)(bad)
  except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
  else:raise AssertionError(('accepted corruption',label))
 reject('missing representative native guard',lambda c:c['templates'][-1]['disequalities'].pop(0),True)
 reject('open hypothesis',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'),True)
 mi=next(j for j,r in enumerate(added['proof'])if r['rule']=='MP');gi=next(j for j,r in enumerate(added['proof'])if r['rule']=='GEN')
 reject('future MP premise',lambda c:c['templates'][-1]['proof'][mi]['args'].__setitem__(0,mi),True)
 reject('wrong GEN binder',lambda c:c['templates'][-1]['proof'][gi]['args'].__setitem__(0,F),True)
 reject('unconditional target native overclaim',lambda c:c['templates'][-1].__setitem__('output',enc(B)),True)
 reject('reversed field direction',lambda c:c['templates'][-1].__setitem__('output',I(enc(B),enc(A))))
 reject('whole Gamma0 overclaim',lambda c:c['templates'][-1].__setitem__('output',I(enc(CG[0]),enc(TG[0]))))
 reject('wrong actual source pin',lambda c:c.__setitem__('source_U_pin','0'*64))
 reject('wrong source field',lambda c:c['definitions'].__setitem__('InputIntermediateWell542',enc(B)))
 reject('unreconstructed canonical field',lambda c:c['definitions'].__setitem__('OutputRetainedCanonicalWell',enc(parse(x,5288))))
 reject('wrong whole-clause source index',lambda c:c['source_positions']['canonical_common_clause_originals'].__setitem__(0,7503))
 reject('altered inherited parent',lambda c:c['templates'][0].__setitem__('output',F))
 assert time.monotonic()-TOTAL_START<25
 report.update(status='NATIVE_SAVED_READBACK_PASS_PENDING_INDEPENDENT_REVIEW',certificate=OUT.name,certificate_sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw),serialized_terms=len(saved['terms']),authoring_terms=len(terms),authoring_nodes=len(nodes),templates=len(done),root_rows=len(added['proof']),guards=len(added['disequalities']),align_steps=dict(steps),branches=dict(branches),required_capture35_to4097={'T_capture_entries':len(capture_entries),'Alpha35_to4097_entries':len(alpha_entries)},negative_controls=negative,tree_nodes_integer_only=sz[name],proof_tree_depth_integer_only=dp[name],seconds=time.monotonic()-TOTAL_START)
except(AssertionError,RecursionError)as e:
 report.update(status='BOUNDED_STOP_NOT_ACCEPTED',error_type=type(e).__name__,error=str(e),seconds=time.monotonic()-TOTAL_START,terms=len(terms),nodes=len(nodes),candidate_saved=OUT.exists())
with GEN.open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
