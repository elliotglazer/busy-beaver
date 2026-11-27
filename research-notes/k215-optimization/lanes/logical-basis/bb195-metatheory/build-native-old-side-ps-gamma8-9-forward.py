"""Two exact old-side PS paired existential-filter clauses, sharing the finite native alpha construction."""
from pathlib import Path
import ast,copy,hashlib,json,time
from datetime import datetime,timezone
OWN=Path(__file__).resolve().parent
seed=OWN/'build-native-old-side-ps-gamma4-forward.py';SPIN='142bc9d9355aefd3f6e1131c7b9adaefb9232ba3aa9808b6ff3355af7a4469f6';assert hashlib.sha256(seed.read_bytes()).hexdigest()==SPIN
SAVED=__file__;__file__=str(seed);exec(compile(seed.read_text(encoding='utf-8-sig').split('\nstart=time.monotonic();steps.clear()')[0],str(seed),'exec'),globals());__file__=SAVED
review=EP/'old-side-ps-gamma5-independent-review.txt';GATE='dcc48a72bc61f9d5ef01a53249b0d7b0cf41a670ce1200e656f44683419c6ac6';assert hashlib.sha256(review.read_bytes()).hexdigest()==GATE
assert sclauses[8:10]==[841,924]and tclauses[8:10]==[7161,7244]
start=time.monotonic();steps.clear();error=None;roots=[];added=[];positions=[];definitions={}
try:
 for index in(8,9):
  A=parse(sp,sclauses[index]);B=parse(w,tclauses[index]);assert fv(A)==fv(B)=={1,17}
  assert A[:2]==('Q',12)and B[:2]==('Q',20)
  assert A[2][2][:2]==('Q',21)and B[2][2][:2]==('Q',12)
  result=align_one(A,B);assert nodes[result][2]==I(enc(A),enc(B))and not nodes[result][3]
  name='oldSidePSGamma'+str(index)+'SpecializedC2ToC1';roots.append(name);added.append(export(name,(),result,[list(p)for p in sorted(required(result))]))
  definitions['SourceGamma'+str(index)]=enc(A);definitions['TargetGamma'+str(index)]=enc(B)
  positions.append({'index':index,'source_clause':sclauses[index],'target_clause':tclauses[index],'rows':len(added[-1]['proof']),'guards':len(added[-1]['disequalities']),'terms_after':len(terms),'nodes_after':len(nodes)})
except(AssertionError,RecursionError)as err:error={'type':type(err).__name__,'message':str(err),'terms':len(terms),'nodes':len(nodes)}
report={'utc':datetime.now(timezone.utc).isoformat(),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_specialization_sha256':SP,'C1_witness_sha256':WP,'previous_Gamma5_independent_gate':GATE,'source_PS':1071,'target_PS':7436,'source_P0':1065,'target_P0':7385,'positions':positions,'alignment_steps':dict(steps),'error':error,'terms':len(terms),'nodes':len(nodes)}
if error is None:
 cert={**base,'format':'native-old-side-ps-gamma8-9-forward-v1','terms':copy.deepcopy(terms),'templates':prefix['templates']+added,'roots':roots,'definitions':definitions,'source_positions':positions,'source_specialization_sha256':SP,'C1_witness_sha256':WP,'parent_certificate_sha256':PIN,'meaning':'Exact ninth and tenth P0 clause comparisons for old-side specialized-C2 PS to C1 PS at input relation40. App(B,z,y) and App(B,x,z) remain separate literal clauses; the parameter3 to22 capture is paid by native Alpha. Actual closed native alpha/implication proofs, no wholeP or U comparison and no raw label substitution rule.'}
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode()
 if len(raw)>=3*1048576:
  report.update({'status':'BOUNDED_STOP_ARTIFACT_CAP','proposed_bytes':len(raw),'seconds':time.monotonic()-start})
  with(OWN/'native-old-side-ps-gamma8-9-forward-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
  print(json.dumps(report,indent=2));raise SystemExit(0)
 assert len(terms)<50000 and len(nodes)<50000
 reader=OWN/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP;body=[]
 for st in ast.parse(reader.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  body.append(st)
 env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay'];done,sz,dp,ct=replay(cert);assert not ct.get('CODE_ALIAS_R00',0)
 negative=[]
 for n in(0,1):
  for mode in('first_guard','middle_guard','last_guard','open_HYP','self_MP','wrong_GEN','swap_inner_edge_orientation','unconditional_clause','whole_PS_overclaim'):
   assert time.monotonic()-start<25
   bad=copy.deepcopy(cert);r=bad['templates'][97+n]
   if mode.endswith('_guard'):r['disequalities'].pop({'first_guard':0,'middle_guard':len(r['disequalities'])//2,'last_guard':len(r['disequalities'])-1}[mode])
   elif mode=='open_HYP':r['proof'][0]['rule']='HYP'
   elif mode=='self_MP':
    j=next(j for j,p in enumerate(r['proof'])if p['rule']=='MP');r['proof'][j]['args'][0]=j
   elif mode=='wrong_GEN':next(p for p in r['proof']if p['rule']=='GEN')['args'][0]=num(17)
   elif mode=='swap_inner_edge_orientation':r['output']=bad['templates'][98-n]['output']
   elif mode=='unconditional_clause':r['output']=cert['definitions']['TargetGamma'+str(n+8)]
   else:r['output']=I(enc(parse(sp,ps2)),enc(parse(w,ps1)));bad['terms']=copy.deepcopy(terms)
   try:replay(bad)
   except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append([n,mode])
   else:raise AssertionError(('malformed proof accepted',n,mode))
 assert time.monotonic()-start<25 and len(terms)<50000
 with(OWN/'native-old-side-ps-gamma8-9-forward-certificate.json').open('xb')as f:f.write(raw)
 report.update({'status':'FINITE_NATIVE_OLD_SIDE_PS_GAMMA8_9_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'negative_controls':negative,'seconds':time.monotonic()-start})
else:report.update({'status':'BOUNDED_STOP_WITHOUT_NEW_CERTIFICATE','seconds':time.monotonic()-start})
with(OWN/'native-old-side-ps-gamma8-9-forward-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
