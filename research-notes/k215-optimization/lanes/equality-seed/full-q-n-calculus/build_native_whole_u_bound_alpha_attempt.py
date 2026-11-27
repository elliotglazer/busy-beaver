"""Capped paid whole-U alpha attempts after actual free27 specialization."""
from pathlib import Path
import ast,copy,json,hashlib,time,sys
H=Path(__file__).resolve().parent
seed=H/'build_native_c2_gamma1_outer_alpha.py';assert hashlib.sha256(seed.read_bytes()).hexdigest()=='b6b192d174cda3ea6e4e74155ce9ac589eaee2f1950ebe2db09f65825d615c78';text=seed.read_text(encoding='utf-8-sig');exec(compile(text.split('source=load(')[0],str(seed),'exec'),globals());exec(compile(ast.Module(body=[n for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)and n.name=='align_one'],type_ignores=[]),str(seed),'exec'),globals())
SIDE=sys.argv[1];assert SIDE in ('old','canonical')
SPIN='aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6';sp=load(H/'native-whole-c2-u-specialization22-to27-linked-certificate.json',SPIN)
HP=parse(sp,sp['definitions']['CaptureSafeFree27Instance']);assert HP[0]=='I'and fv(HP)=={1,27}
w=load(S/'native-c1-whole-witness-coordinate-certificate.json','4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86');src=load(S/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f')
A,B=(parse(w,18676),HP[1])if SIDE=='old'else(HP[2],parse(src,9325));assert fv(A)==fv(B)=={1,27}
start=time.monotonic();error=None;out=None
try:out=align_one(A,B);assert nodes[out][2]==I(enc(A),enc(B))and not nodes[out][3]
except(AssertionError,RecursionError)as e:error={'type':type(e).__name__,'message':str(e),'nodes':len(nodes),'terms':len(terms)}
report={'attempt':'paid whole '+SIDE+' U alpha after free27 specialization','specialization_pin':SPIN,'error':error,'terms':len(terms),'nodes':len(nodes),'align_steps':dict(steps),'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
if out is not None:
 name='c1OldUToSpecializedC2OldU'if SIDE=='old'else'specializedC2CanonicalUToC1CanonicalU';added=[export(name,(),out,[list(p)for p in sorted(required(out))])]
 cert={**base,'format':'native-whole-'+SIDE+'-u-alpha-v1','templates':prefix['templates']+added,'roots':[name],'definitions':{'Input':enc(A),'Output':enc(B)},'specialization_source_pin':SPIN,'parent_certificate_sha256':PIN,'meaning':'Actual closed bound-alpha conversion of exact U endpoints. No source shift or arbitrary substitution rule.'}
 p=M/'check-native-library-q218.py';rb=[]
 for st in ast.parse(p.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  rb.append(st)
 env={'__file__':str(p)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(p),'exec'),env);done,sz,dp,ct=env['ns']['replay'](cert);raw=(json.dumps(cert,separators=(',',':'))+'\n').encode()
 if len(raw)<3*1048576:
  with(H/('native-whole-'+SIDE+'-u-alpha-certificate.json')).open('xb')as f:f.write(raw)
  report.update({'status':'NATIVE_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'root_rows':len(added[0]['proof'])})
 else:report.update({'status':'BOUNDED_STOP_ARTIFACT_CAP','proposed_bytes':len(raw)})
else:report['status']='BOUNDED_STOP_NO_WHOLE_ALPHA_PROOF'
assert time.monotonic()-start<25
with(H/('whole-'+SIDE+'-u-alpha-attempt.json')).open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
