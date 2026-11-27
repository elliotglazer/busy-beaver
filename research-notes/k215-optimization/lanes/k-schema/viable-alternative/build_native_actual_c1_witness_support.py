"""Actual C1 witness D27/D28/Well to literal canonical C1 support fields."""
from pathlib import Path
from functools import lru_cache,wraps
from collections import Counter
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory'
p=H/'build_native_actual_c2_witness_support.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='c7f99e696922ac6a4c372136357e4cc018c96f67aee9df6208d9d9b28b84ba86'
text=p.read_text();exec(compile(text.split('old=load(')[0],str(p),'exec'))
functions={'parse','inspect','conjunction','aa','iff','nb','parse_nb','implication_map','align'}
exec(compile(ast.Module(body=[n for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)and n.name in functions],type_ignores=[]),str(p),'exec'))
OP='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
old=load(H/'native-c1-whole-witness-coordinate-certificate.json',OP);source=load(H/'x0-full-definition-block-v1.json',SP)
io,ao,eo,do=inspect(old);isrc,asrc,esrc,dsrc=inspect(source)
wr=next(s for s in old['templates']if s['name']=='c1Coordinates_emptySourceHasTypedUCompositionWitnessFixed')
premise,result=io(wr['output']);assert premise==old['definitions']['SourcePremise']
d27,ex28=ao(eo(result,27));body28=eo(ex28,28);bundle,graphs=ao(body28);d28,j=ao(bundle);well,j=ao(j)
assert (d27,d28,well)==(6544,6548,6563)
j=source['roots']['X0Composition_X17'];assert j==9457
for row,support,extra in ((19,20,4),(21,22,4),(23,24,3),(25,26,3)):
 _,j=dsrc(j,row);_,j=dsrc(j,support)
 for _ in range(extra):_,j=isrc(j)
_,j=isrc(j);assert j==9426
nd27,j=asrc(esrc(j,27));nd28,j=asrc(esrc(j,28));nwell,j=asrc(j)
assert (nd27,nd28,nwell)==(589,594,2210)
old_fields=[parse(old,r)for r in(d27,d28,well)];new_fields=[parse(source,r)for r in(nd27,nd28,nwell)]
A=conjunction(old_fields[0],conjunction(old_fields[1],old_fields[2]));B=conjunction(new_fields[0],conjunction(new_fields[1],new_fields[2]))
assert fv(A)==fv(B)=={1,27,28}
ff=('F',);start=time.monotonic();steps=Counter()
try:
 f,r=align(A,B);assert nodes[f][2]==I(enc(A),enc(B))and nodes[r][2]==I(enc(B),enc(A))
 sc=export('actualC1WitnessSupportToCanonicalSupport',(),f,[list(p)for p in sorted(required(f))])
 for a,b in sc['disequalities']:assert terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]
 cert={**base,'format':'native-actual-c1-witness-support-v1','templates':prefix['templates']+[sc],'roots':[sc['name']],'parent_certificate_sha256':PIN,'old_witness_sha256':OP,'full_x0_sha256':SP,'definitions':dict(zip(['OldType27_28','CanonicalC1Type27_28','OldDomain27','OldDomain28','OldWell27_28','CanonicalC1Domain27','CanonicalC1Domain28','CanonicalC1Well27_28'],[enc(A),enc(B),*[enc(x)for x in old_fields],*[enc(x)for x in new_fields]])),'meaning':'The D27/D28/Well fields extracted from the actual Ex27/Ex28 composition witness imply the literal C1 output domain/support fields589/594/2210. Both free witness coordinates remain27/28. No P/U or whole output claim.'}
 reader=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1'
 env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);done,sizes,depths,counts=env['ns']['replay'](cert)
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20 and time.monotonic()-start<25
 out=H/'native-actual-c1-witness-support-certificate.json';assert not out.exists();out.write_bytes(raw)
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'NATIVE_C1_SUPPORT_REPLAY_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'terms':len(terms),'nodes':len(nodes),'rows':len(sc['proof']),'guards':len(sc['disequalities']),'seconds':time.monotonic()-start,'align_steps':dict(steps),'tree_nodes':sizes[sc['name']],'tree_depth':depths[sc['name']],'source_fields':[d27,d28,well],'canonical_fields':[nd27,nd28,nwell],'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
except(AssertionError,RecursionError)as e:
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_STOP_NO_CERTIFICATE','error':str(e),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-start,'align_steps':dict(steps)}
out=H/'native-actual-c1-witness-support-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
