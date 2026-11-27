"""Bounded actual UI on the completed C2 U implication, free22 to27."""
from pathlib import Path
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent
seed=H/'build_native_c2_gamma1_outer_alpha.py';assert hashlib.sha256(seed.read_bytes()).hexdigest()=='b6b192d174cda3ea6e4e74155ce9ac589eaee2f1950ebe2db09f65825d615c78'
exec(compile(seed.read_text(encoding='utf-8-sig').split('source=load(')[0],str(seed),'exec'),globals())
UPIN='2b7f0c3c760222d6590cca99f8284b8f69859f609d588a74e342407a16c094bf';u=load(S/'native-whole-c2-u-forward-linked-certificate.json',UPIN)
src=load(S/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f');w=load(S/'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad')
A=parse(u,u['output']);assert A==('I',parse(w,18676),parse(src,13199))and fv(A)=={1,22}
B=subst(A,22,27);assert fv(B)=={1,27};start=time.monotonic();stage='transport';partial=None;stages=[];error=None
try:
 tf,tr=Transport(A,22,27);assert nodes[tf][2]==I(E(num(27),num(22)),I(enc(A),enc(B)));partial=tf
 stages.append({'stage':'closed_transport','nodes':len(nodes),'terms':len(terms),'guards':len(required(tf))});stage='target_vacuity'
 v=Vac(B,22);assert nodes[v][2]==I(enc(B),Q(num(22),enc(B)))
 stages.append({'stage':'closed_target_vacuity','nodes':len(nodes),'terms':len(terms),'guards':len(required(v))});stage='specialization'
 swapped=mp(call('exchange',E(num(27),num(22)),enc(A),enc(B)),tf)
 out=apps(call('nativeSpecializationQuantifiedInputs',num(22),num(27),enc(A),enc(B)),gen(num(22),swapped),gen(num(22),v))
 assert nodes[out][2]==I(Q(num(22),enc(A)),enc(B))and not nodes[out][3]
 name='c2WholeUImplicationSpecialization22To27';scope='Closed native Q22(H)->S(H,22,27), where H is the exact completed C2 U implication. No claim yet to have consumed the H proof or converted either endpoint to C1 binders.'
except(AssertionError,RecursionError)as e:
 error={'stage':stage,'type':type(e).__name__,'message':str(e),'nodes':len(nodes),'terms':len(terms)}
 if partial is None:out=None
 else:
  out=partial;name='c2WholeUImplicationTransport22To27';scope='Only the exact closed conditional E27,22->(H->S(H,22,27)) survived the bounded UI attempt; target vacuity/specialization remain absent.'
report={'attempt':'actual completed whole C2 U free22 to27 specialization','source_pin':UPIN,'stages':stages,'obstruction':error,'nodes':len(nodes),'terms':len(terms),'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
if out is not None:
 added=[export(name,(),out,[list(p)for p in sorted(required(out))])]
 cert={**base,'format':'native-whole-c2-u-specialization-attempt-v1','templates':prefix['templates']+added,'roots':[name],'definitions':{'ExactC2UImplication':enc(A),'ExactCaptureSafeFree27Instance':enc(B)},'source_whole_u_sha256':UPIN,'parent_certificate_sha256':PIN,'meaning':scope}
 p=M/'check-native-library-q218.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
 for st in ast.parse(p.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  body.append(st)
 env={'__file__':str(p)};exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),env);replay=env['ns']['replay']
 done,sizes,depths,counts=replay(cert);assert not counts.get('CODE_ALIAS_R00',0)
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode()
 if len(raw)<3*1048576:
  negative=[]
  for mode in ('delete_guard','open_hypothesis','future_mp','wrong_output','wrong_gen_binder'):
   bad=copy.deepcopy(cert);root=bad['templates'][-1]
   if mode=='delete_guard':del root['disequalities'][0]
   elif mode=='open_hypothesis':root['proof'][0]['rule']='HYP'
   elif mode=='future_mp':
    j=next(j for j,r in enumerate(root['proof'])if r['rule']=='MP');root['proof'][j]['args'][0]=j
   elif mode=='wrong_output':root['output']=enc(B)
   else:
    j=next(j for j,r in enumerate(root['proof'])if r['rule']=='GEN');root['proof'][j]['args'][0]=F if root['proof'][j]['args'][0]!=F else ZERO
   try:replay(bad)
   except(AssertionError,KeyError,IndexError):negative.append(mode)
   else:raise AssertionError(('accepted mutation',mode))
  assert time.monotonic()-start<25
  filename='native-whole-c2-u-specialization22-to27-certificate.json'if error is None else'native-whole-c2-u-conditional-transport22-to27-certificate.json'
  with(H/filename).open('xb')as f:f.write(raw)
  report.update({'status':'BOUNDED_NATIVE_SUPPLIER_PASS_PENDING_INDEPENDENT_REVIEW','certificate':filename,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'root':name,'root_rows':len(added[0]['proof']),'guards':len(added[0]['disequalities']),'tree_nodes':sizes[name],'tree_depth':depths[name],'negative_controls':negative,'seconds':time.monotonic()-start})
 else:report.update({'status':'BOUNDED_STOP_ARTIFACT_TOO_LARGE','proposed_bytes':len(raw),'root_rows':len(added[0]['proof'])})
else:report['status']='BOUNDED_STOP_BEFORE_COMPLETE_TRANSPORT'
with(H/'whole-c2-u-specialization22-to27-attempt.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
