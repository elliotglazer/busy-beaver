"""First paid outer-alpha step on exact supplied C1 Compose32530."""
from pathlib import Path
import hashlib,json,copy,time
H=Path(__file__).resolve().parent
p=H/'build_native_actual_c1_compose_output.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='047567bd1289c4c2d2da0c25e7ee03a1423386fdaa9c6005ef7631af3da18f1a'
exec(compile(p.read_text().split('\ntry:\n')[0],str(p),'exec'))
START=time.monotonic();steps.clear();assert A==parse(witness,32530)and A[0:2]==('Q',6)
Original=A;Body=A[2];First=('Q',29,subst(Body,6,29));Final=('Q',29,('I',First[2][1],('Q',30,subst(First[2][2][2],7,30))))
assert First[2][0]=='I'and First[2][2][0:2]==('Q',7)
assert fv(Original)==fv(First)==fv(Final)=={1,23,25,27}
try:
 f,r=Alpha(Body,6,29);assert nodes[f][2]==I(enc(Original),enc(First))
 sc=export('c1ComposeOuter6To29',(),f,[list(g)for g in sorted(required(f))])
 for a,b in sc['disequalities']:assert terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]
 cert={**base,'format':'native-c1-compose-outer6to29-v1','templates':prefix['templates']+[sc],'roots':[sc['name']],'parent_certificate_sha256':PIN,'source_witness_sha256':'4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86','full_x0_sha256':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','definitions':{'OriginalCompose32530':enc(Original),'FirstOuter29Compose':enc(First)},'meaning':'Exact original Compose32530 implies its capture-safe first outer binder6->29 alpha-conversion, inner binder7 unchanged. No canonical graph conversion or full Compose claim.'}
 reader=H/'review_native_empty_relation_steps.py';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);done,sizes,depths,counts=env['ns']['replay'](cert)
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20 and time.monotonic()-START<25
 out=H/'native-c1-compose-outer6to29-certificate.json';assert not out.exists();out.write_bytes(raw)
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C1_COMPOSE_OUTER6TO29_REPLAY_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'nodes':len(nodes),'templates':len(done),'rows':len(sc['proof']),'guards':len(sc['disequalities']),'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
except(AssertionError,RecursionError)as e:
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_C1_COMPOSE_OUTER6TO29_STOPPED','error':str(e),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
out=H/'native-c1-compose-outer6to29-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
