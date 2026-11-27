"""One closed C1 common-P0 child: exact Gamma4 equality filter."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,copy,time
H=Path(__file__).resolve().parent
seed=H/'build_native_actual_c1_compose_output.py';assert hashlib.sha256(seed.read_bytes()).hexdigest()=='047567bd1289c4c2d2da0c25e7ee03a1423386fdaa9c6005ef7631af3da18f1a'
exec(compile(seed.read_text().split('\ntry:\n')[0],str(seed),'exec'))
START=time.monotonic();steps.clear();AP='39b2264ae1ec5c42bb94046fc34131b0e13379e047595ed27c57508259271ebd';aligned=load(H/'native-c1-whole-p-both-outer-certificate.json',AP)
def eleven(c,j):
 out=[]
 for _ in range(10):a,j=split_and(c,j);out.append(a)
 return out+[j]
oldclauses=eleven(aligned,9149);newclauses=eleven(source,7073);assert oldclauses[4]==8893 and newclauses[4]==6498
A=parse(aligned,8893);B=parse(source,6498);assert fv(A)==fv(B)=={1,29}
try:
 proof=align_one(A,B);assert nodes[proof][2]==I(enc(A),enc(B));name='c1AlignedP0Gamma4ToCanonicalGamma4'
 sc=export(name,(),proof,[list(g)for g in sorted(required(proof))])
 for a,b in sc['disequalities']:assert terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]
 cert={**base,'format':'native-c1-common-p0-gamma4-v1','terms':terms,'templates':prefix['templates']+[sc],'roots':[name],'parent_certificate_sha256':PIN,'aligned_whole_p_sha256':AP,'source_witness_sha256':'4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86','full_x0_sha256':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','definitions':{'ActualAlignedOldGamma4_8893':enc(A),'CanonicalC1Gamma4_6498':enc(B)},'source_p0_fields':[9149,7073],'source_gamma_index':4,'meaning':'Actual C1 aligned common-P0 Gamma4_8893 implies literal canonical6498 at free relation29. Complete closed native alignment uses exact binders/probes and no C2 proof relabeling. No other clause/P0/P/U/C1 claim.'}
 reader=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);done,sz,dp,ct=env['ns']['replay'](cert)
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-START<25
 dest=H/'native-c1-common-p0-gamma4-certificate.json';assert not dest.exists();dest.write_bytes(raw)
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C1_GAMMA4_NATIVE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'rows':len(sc['proof']),'guards':len(sc['disequalities']),'terms':len(terms),'nodes':len(nodes),'steps':dict(steps),'seconds':time.monotonic()-START,'source_p0_fields':[9149,7073],'source_clause_fields':[8893,6498],'free_labels':[1,29]}
except(AssertionError,RecursionError)as e:
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_GAMMA4_STOP_NO_CERTIFICATE','error':str(e),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-START}
report['producer_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest();dest=H/'native-c1-common-p0-gamma4-generation.json';assert not dest.exists();dest.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
