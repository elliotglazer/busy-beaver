"""Actual vacuity and domain conversion for the two C2 witness binders."""
from pathlib import Path
import hashlib,json,ast,time,copy
H=Path(__file__).resolve().parent
setup=H/'build_native_c2_canonical_empty_antecedent.py';assert hashlib.sha256(setup.read_bytes()).hexdigest()=='657cc420b412ac88ed6d39c3207eb12296a54b0488bb061d3f62bed76921bfe4'
exec(compile(setup.read_text().split('try:\n f,r=align')[0],str(setup),'exec'))
START=time.monotonic()
# A bounded local cap, with the accepted imported builders left unchanged.
def T(k,*a):
 key=(k,*a)
 if key not in ix:
  assert len(terms)<50000 and time.monotonic()-START<25;ix[key]=len(terms);terms.append(list(key))
 return ix[key]
support=load(H/'native-actual-c2-witness-support-certificate.json','f33735e890391d347f4ab9faae0543f6b4ec95c1016e3a70e210a0e64a530c2d')
Do=parse(support,support['definitions']['OldDomain22']);Dn=parse(support,support['definitions']['ActualC2Domain22'])
assert fv(B)=={1,17} and fv(Do)==fv(Dn)=={1,22}
proofs=[('canonicalEmptyClass17VacuousAt22',Vac(B,22)),('canonicalEmptyClass17VacuousAt23',Vac(B,23)),('oldWitnessDomain22VacuousAt23',Vac(Do,23)),('oldWitnessDomain22ToActualC2Domain22',align(Do,Dn)[0])]
added=[export(name,(),p,[list(g)for g in sorted(required(p))])for name,p in proofs]
for s in added:
 for a,b in s['disequalities']:assert terms[a][0]==terms[b][0]=='NUM' and terms[a][1]!=terms[b][1]
cert={**base,'format':'native-c2-witness-sideconditions-v1','templates':prefix['templates']+added,'roots':[s['name']for s in added],'parent_certificate_sha256':PIN,'definitions':{'CanonicalEmptyClass17':enc(B),'OldDomain22':enc(Do),'ActualC2Domain22':enc(Dn)},'meaning':'Actual native H->Q22H, H->Q23H, Dold22->Q23Dold22 and Dold22->Dactual22. Same-binder cases use the paid recursive Vac/Alpha implementation.'}
reader=H/'review_native_empty_relation_steps.py';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);done,sizes,depths,counts=env['ns']['replay'](cert)
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20 and time.monotonic()-START<25
out=H/'native-c2-witness-sideconditions-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'ACTUAL_SIDE_CONDITIONS_NATIVE_REPLAY_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'nodes':len(nodes),'templates':len(done),'roots':{s['name']:{'rows':len(s['proof']),'guards':len(s['disequalities'])}for s in added},'recursive_branches':dict(branches),'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
out=H/'native-c2-witness-sideconditions-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
