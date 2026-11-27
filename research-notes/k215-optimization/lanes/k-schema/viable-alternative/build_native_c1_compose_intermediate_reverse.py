"""C1 Compose reverse intermediate-existential child, exact input Apps and binder."""
from pathlib import Path
import hashlib,json,copy,time
H=Path(__file__).resolve().parent
p=H/'build_native_actual_c1_compose_output.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='047567bd1289c4c2d2da0c25e7ee03a1423386fdaa9c6005ef7631af3da18f1a'
exec(compile(p.read_text().split('\ntry:\n')[0],str(p),'exec'))
START=time.monotonic();steps.clear()
def matrix(c,root):
 t=c['terms'];j=root;domains=[]
 for _ in range(2):
  z=t[j];assert z[0]=='Q';v=t[z[1]][1];d,j=imp(c,z[2]);domains.append((v,d))
 forward,backward=split_and(c,j);app,rest=imp(c,forward);assert imp(c,backward)==[rest,app];return domains,j,app,rest
od,om,oa,oe=matrix(witness,32530);nd,nm,na,ne=matrix(source,9402)
assert oe==32521 and ne==9393
ob=ex(witness,oe,33);odomain,oconj=split_and(witness,ob);of,og=split_and(witness,oconj)
nb=ex(source,ne,31);ndomain,nconj=split_and(source,nb);nf,ng=split_and(source,nconj)
assert (odomain,of,og)==(30840,30891,32512)and(ndomain,nf,ng)==(1006,2933,2770)
orig=parse(witness,oe);assert fv(orig)=={1,6,7,23,25}
A=subst(subst(orig,6,29),7,30);B=parse(source,ne);assert fv(A)==fv(B)=={1,23,25,29,30}
try:
 f=align_one(B,A);assert nodes[f][2]==I(enc(B),enc(A))
 sc=export('c1ComposeIntermediateCanonicalToOld',(),f,[list(g)for g in sorted(required(f))])
 for a,b in sc['disequalities']:assert terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]
 cert={**base,'format':'native-c1-compose-intermediate-reverse-v1','templates':prefix['templates']+[sc],'roots':[sc['name']],'parent_certificate_sha256':PIN,'source_witness_sha256':'4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86','full_x0_sha256':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','definitions':{'OldIntermediateAtMembers29_30':enc(A),'LiteralCanonicalIntermediate9393':enc(B)},'meaning':'Literal canonical intermediate ExD31 using Apps2933/2770 and D1006 implies old ExD33(App23(29,33) AND App25(33,30)), with the binder change paid natively. Outer6/7 to29/30 and full Compose are not inferred. No Fun, P or U claim.'}
 reader=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);done,sizes,depths,counts=env['ns']['replay'](cert)
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20 and time.monotonic()-START<25
 out=H/'native-c1-compose-intermediate-reverse-certificate.json';assert not out.exists();out.write_bytes(raw)
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C1_COMPOSE_INTERMEDIATE_REVERSE_REPLAY_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'nodes':len(nodes),'templates':len(done),'rows':len(sc['proof']),'guards':len(sc['disequalities']),'alignment_steps':dict(steps),'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
except(AssertionError,RecursionError)as e:
 report={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_C1_COMPOSE_INTERMEDIATE_REVERSE_STOPPED','error':str(e),'terms':len(terms),'nodes':len(nodes),'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
out=H/'native-c1-compose-intermediate-reverse-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
