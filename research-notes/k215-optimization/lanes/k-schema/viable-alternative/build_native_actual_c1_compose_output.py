"""Exact old supplied C1 Compose25,23,27 to literal canonical Compose9402."""
from pathlib import Path
import hashlib,json,copy,time
H=Path(__file__).resolve().parent
p=H/'build_native_c1_canonical_total_input.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='37e05a8304ad077a01f2f6bae27c250d5ed784401522b1c16d686bb30b7d1913'
exec(compile(p.read_text().split('\ntry:\n')[0],str(p),'exec'))
START=time.monotonic();steps.clear()
def imp(c,j):z=c['terms'][j];assert z[0]=='I';return z[1:]
def ex(c,j,label):
 ts=c['terms'];q,f=imp(c,j);assert ts[f]==['NUM',1]and ts[q][0]=='Q'and ts[ts[q][1]]==['NUM',label];body,f=imp(c,ts[q][2]);assert ts[f]==['NUM',1];return body
root=next(s for s in witness['templates']if s['name']=='c1Coordinates_emptySourceHasTypedUCompositionWitnessFixed');_,oldC=imp(witness,root['output']);d27,e28=split_and(witness,ex(witness,oldC,27));body=ex(witness,e28,28);bundle,graphs=split_and(witness,body);fun,oldCompose=split_and(witness,graphs)
assert oldCompose==witness['definitions']['Compose_g32_f31_h3']==32530 and fun==34205
j=source['roots']['X0Composition_X17'];assert j==9457
for row,support,n in((19,20,4),(21,22,4),(23,24,3),(25,26,3)):
 for label in(row,support):
  z=source['terms'][j];assert z[0]=='Q'and source['terms'][z[1]]==['NUM',label];_,j=imp(source,z[2])
 for _ in range(n):_,j=imp(source,j)
_,j=imp(source,j);assert j==9426;_,j=split_and(source,ex(source,j,27));_,j=split_and(source,ex(source,j,28))
for expected in(2210,7079,9325):field,j=split_and(source,j);assert field==expected
newFun,newCompose=split_and(source,j);assert newFun==9385 and newCompose==9402
A=parse(witness,oldCompose);B=parse(source,newCompose);assert fv(A)==fv(B)=={1,23,25,27}
try:
 p=align_one(A,B);assert nodes[p][2]==I(enc(A),enc(B))
 sc=export('actualC1OldComposeToCanonicalCompose',(),p,[list(g)for g in sorted(required(p))])
 for a,b in sc['disequalities']:assert terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]
 cert={**base,'format':'native-actual-c1-compose-output-v1','templates':prefix['templates']+[sc],'roots':[sc['name']],'parent_certificate_sha256':PIN,'source_witness_sha256':'4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86','full_x0_sha256':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','definitions':{'ActualOldWitnessCompose25_23_27':enc(A),'CanonicalC1Compose9402':enc(B)},'meaning':'Exact old Compose32530 from the actual supplied Ex27/Ex28 witness implies literal canonical C1 Compose9402. Roles g25 after f23, output h27 are fixed. No P/U, Fun or whole C1 claim.'}
 reader=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);done,sizes,depths,counts=env['ns']['replay'](cert)
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20 and time.monotonic()-START<25
 out=H/'native-actual-c1-compose-output-certificate.json';assert not out.exists();out.write_bytes(raw)
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C1_COMPOSE_OUTPUT_NATIVE_REPLAY_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'nodes':len(nodes),'templates':len(done),'rows':len(sc['proof']),'guards':len(sc['disequalities']),'alignment_steps':dict(steps),'recursive_branches':dict(branches),'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
except(AssertionError,RecursionError)as e:
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_C1_COMPOSE_OUTPUT_STOPPED','error':str(e),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
out=H/'native-actual-c1-compose-output-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
