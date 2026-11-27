"""Three bounded cases reusing the exact accepted recursive core."""
from pathlib import Path
import hashlib
DRIVER=Path(__file__).with_name('build_native_recursive_example.py')
assert hashlib.sha256(DRIVER.read_bytes()).hexdigest()=='03b85864995b80f6248d2ae93c03b2bc5b3f4ea2aa587be18bf1f2ce9fddb5b3'
source_text=DRIVER.read_text()
assert source_text.count("\nsource=('Q'")==1
prefix=source_text.split("\nsource=('Q'",1)[0]
oldpath="P=HERE/'native-r-only-local-library.json'"
oldpin="PARENT='89932d741645a2add40089d7e10039f0d08b498d9441a0e5c617f74a777444f0'"
assert prefix.count(oldpath)==1 and prefix.count(oldpin)==1
prefix=prefix.replace(oldpath,"P=HERE/'native-positive-recursive-example.json'").replace(oldpin,"PARENT='e398e92f09116b6b99b437c531b55e8da7d73e03069a02a4182c89648f878fb4'")
exec(compile(prefix,str(DRIVER),'exec'))
CASES=[
 ('implicationDiagonal',('I',('R',1,1),('Q',1,('R',1,2))),1,3,('I',('R',3,3),('Q',1,('R',1,2)))),
 ('protectedFalsity',('I',('F',),('Q',2,('R',2,1))),1,3,('I',('F',),('Q',2,('R',2,3)))),
 ('sameVariable',('R',1,2),1,1,('R',1,2))]
added=[];cases=[]
for name,a,x,y,b in CASES:
 assert subst(a,x,y)==b
 before=branches.copy();f,r=Alpha(a,x,y)
 added.extend([export(name+'Forward',(),f),export(name+'Reverse',(),r)])
 cases.append({'name':name,'source_ast':a,'x':x,'y':y,'expected_target_ast':b,'branch_delta':dict(branches-before)})
assert all(branches[k]for k in ['T_implication','T_atom_Diagonal','V_implication','V_false','Alpha_identity','T_identity','T_safe_quantifier'])
cert={'format':'finite-native-positive-recursive-cases-v1','terms':terms,'templates':base['templates']+added,
 'roots':[s['name']for s in added],'parent_certificate_sha256':PARENT,'source_pin':base['source_pin'],'meaning':base['meaning']}
data=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(data)<1048576
(HERE/'native-positive-recursive-cases.json').write_bytes(data)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_RECURSIVE_CASES_PRODUCER_TYPED',
 'certificate_sha256':hashlib.sha256(data).hexdigest(),'certificate_bytes':len(data),'parent_sha256':PARENT,
 'templates':len(cert['templates']),'term_nodes':len(terms),'proof_builder_nodes':len(nodes),
 'root_rows':{s['name']:len(s['proof'])for s in added},'cases':cases,'branches':dict(branches),
 'recursive_calls':trace,'new_rules':sorted({r['rule']for s in added for r in s['proof']}),
 'scope':'Three concrete extensions reuse the accepted driver core unchanged. Literal caps apply; no all-input script totality or formal compiler theorem.'}
(HERE/'native-positive-recursive-cases-generation.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k!='recursive_calls'}))
