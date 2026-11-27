"""Bounded first outer-alpha attempt for actual C1 whole P."""
from pathlib import Path
import hashlib,json,copy,time
H=Path(__file__).resolve().parent
p=H/'build_native_actual_c1_compose_output.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='047567bd1289c4c2d2da0c25e7ee03a1423386fdaa9c6005ef7631af3da18f1a'
exec(compile(p.read_text().split('\ntry:\n')[0],str(p),'exec'))
START=time.monotonic();Original=parse(witness,7415);assert Original[0:2]==('Q',17);Body=Original[2];First=('Q',29,subst(Body,17,29));assert fv(Original)==fv(First)=={1,27}
try:
 f,r=Alpha(Body,17,29);assert nodes[f][2]==I(enc(Original),enc(First));sc=export('c1WholePFirstOuter17To29',(),f,[list(g)for g in sorted(required(f))])
 cert={**base,'format':'native-c1-whole-p-first-outer-v1','templates':prefix['templates']+[sc],'roots':[sc['name']],'parent_certificate_sha256':PIN,'definitions':{'OriginalP7415':enc(Original),'FirstOuter29P':enc(First)},'meaning':'Paid first outer binder17->29 in actual old P7415 only; no canonical P0 conversion.'}
 reader=H/'review_native_empty_relation_steps.py';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);done,sizes,depths,counts=env['ns']['replay'](cert);raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20 and time.monotonic()-START<25
 out=H/'native-c1-whole-p-first-outer-certificate.json';assert not out.exists();out.write_bytes(raw)
 r={'status':'WHOLE_P_FIRST_OUTER_NATIVE_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'nodes':len(nodes),'rows':len(sc['proof']),'guards':len(sc['disequalities']),'seconds':time.monotonic()-START}
except(AssertionError,RecursionError)as e:r={'status':'BOUNDED_WHOLE_P_FIRST_OUTER_STOPPED_NO_CERTIFICATE','error':str(e),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-START}
r['producer_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest();out=H/'native-c1-whole-p-first-outer-generation.json';assert not out.exists();out.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
