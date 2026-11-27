"""Bounded exact first outer U alpha step; no P definition replacement."""
from pathlib import Path
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent
seed=H/'build_native_actual_c2_u_output_app.py';assert hashlib.sha256(seed.read_bytes()).hexdigest()=='36d861688dfbb79dbc1dce25c95ae5081e603d791bb17da829d963d0ea9c7bf7'
body=[]
for st in ast.parse(seed.read_text()).body:
 if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='source'for t in st.targets):break
 body.append(st)
exec(compile(ast.Module(body=body,type_ignores=[]),str(seed),'exec'),globals())
old=load('old');A=parse(old,18676);assert A[0:2]==('Q',40);bodyA=A[2];assert 24 not in fv(bodyA)-{40}
start=time.monotonic();steps=Counter()
try:
 forward,reverse=Alpha(bodyA,40,24);B=('Q',24,subst(bodyA,40,24))
 assert nodes[forward][2]==I(enc(A),enc(B));assert nodes[reverse][2]==I(enc(B),enc(A))
 added=[export('oldU22OuterRow40To24',(),forward,[list(p)for p in sorted(required(forward))])]
 cert={**base,'format':'native-old-u-outer-row-alpha-v1','templates':prefix['templates']+added,'roots':[s['name']for s in added],'definitions':{'old_U18676':enc(A),'outer_row24_U':enc(B)},'parent_certificate_sha256':INPUTS['parent'][1],'old_witness_sha256':INPUTS['old'][1],'meaning':'Only first actual outer Q40 alpha to Q24. Exact old P bodies preserved capture-safely. No replacement by actual P, remaining outer support/witness alpha, or U-to-actual-U claim.'}
 p=INPUTS['reader'][0];rb=[]
 for st in ast.parse(p.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  rb.append(st)
 env={'__file__':str(p)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(p),'exec'),env)
 done,sizes,depths,counts=env['ns']['replay'](cert)
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576,('artifact cap',len(raw));assert time.monotonic()-start<25
 with(H/'native-old-u-outer-row-alpha-certificate.json').open('xb')as f:f.write(raw)
 report={'status':'NATIVE_REPLAY_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'root_rows':len(added[0]['proof']),'guards':len(added[0]['disequalities'])}
except(AssertionError,RecursionError)as e:
 report={'status':'BOUNDED_STOP_NO_OUTER_U_CERTIFICATE','exception':type(e).__name__,'error':str(e)}
report.update({'utc':datetime.now(timezone.utc).isoformat(),'seconds':time.monotonic()-start,'nodes':len(nodes),'terms':len(terms),'branches':dict(branches),'active_driver_stack':repr(stack)[-1500:],'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()})
with(H/'native-old-u-outer-row-alpha-generation.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
