"""Separate exact target vacuity for the C2 whole-U free27 instance."""
from pathlib import Path
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent
seed=H/'build_native_whole_c2_u_specialization22_to27_v1.py';assert hashlib.sha256(seed.read_bytes()).hexdigest()=='fd165a7c52a8322befbd219f6f5813d97ddc8991dd0678811530d47b1eeb7700'
exec(compile(seed.read_text().split('B=subst(A,22,27)')[0],str(seed),'exec'),globals())
B=subst(A,22,27);assert fv(B)=={1,27};start=time.monotonic();error=None;out=None
try:
 out=Vac(B,22);assert nodes[out][2]==I(enc(B),Q(num(22),enc(B)))and not nodes[out][3]
except(AssertionError,RecursionError)as e:error={'type':type(e).__name__,'message':str(e),'nodes':len(nodes),'terms':len(terms)}
report={'source_pin':UPIN,'stage':'target vacuity only in fresh authoring pool','obstruction':error,'nodes':len(nodes),'terms':len(terms),'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
if out is not None:
 name='c2WholeUFree27InstanceVacuity22';added=[export(name,(),out,[list(p)for p in sorted(required(out))])]
 cert={**base,'format':'native-whole-c2-u-free27-vacuity22-v1','templates':prefix['templates']+added,'roots':[name],'definitions':{'ExactC2UImplication':enc(A),'ExactCaptureSafeFree27Instance':enc(B)},'source_whole_u_sha256':UPIN,'parent_certificate_sha256':PIN,'meaning':'Exact closed native Hprime -> Q22 Hprime, Hprime=S(H,22,27) for the source-pinned whole C2 U implication. No Hprime theorem or canonical C1 conversion is assumed.'}
 p=M/'check-native-library-q218.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';body=[]
 for st in ast.parse(p.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  body.append(st)
 env={'__file__':str(p)};exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),env);replay=env['ns']['replay']
 done,sizes,depths,counts=replay(cert);assert not counts.get('CODE_ALIAS_R00',0);raw=(json.dumps(cert,separators=(',',':'))+'\n').encode()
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
  filename='native-whole-c2-u-free27-vacuity22-certificate.json'
  with(H/filename).open('xb')as f:f.write(raw)
  report.update({'status':'BOUNDED_NATIVE_SUPPLIER_PASS_PENDING_INDEPENDENT_REVIEW','certificate':filename,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'root':name,'root_rows':len(added[0]['proof']),'guards':len(added[0]['disequalities']),'tree_nodes':sizes[name],'tree_depth':depths[name],'negative_controls':negative,'seconds':time.monotonic()-start})
 else:report.update({'status':'BOUNDED_STOP_ARTIFACT_TOO_LARGE','proposed_bytes':len(raw),'root_rows':len(added[0]['proof'])})
else:report['status']='BOUNDED_STOP_NO_VACUITY_CERTIFICATE'
with(H/'whole-c2-u-free27-vacuity22-generation.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
