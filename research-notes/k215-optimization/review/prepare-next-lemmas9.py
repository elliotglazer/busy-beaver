from pathlib import Path
import ast,base64,hashlib,json,zlib
R=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization');B=R/'lanes/champion-lean-build';sha=lambda b:hashlib.sha256(b).hexdigest()
m=json.loads((R/'lanes/efa-lean/HornRules-build-request.json').read_text());raw=(R/m['source_path']).read_bytes();assert sha(raw)==m['sha256'];name=m['module'].replace('.','/')+'.lean';dst=B/'project'/name;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(raw)
for p in m['source_pins']:assert sha((R/p['path']).read_bytes())==p['sha256']
data={name:base64.b64encode(raw).decode()};hashes={name:sha(raw)}
audit=('module\npublic import '+m['module']+'\n'+''.join('#check @'+x+'\n#print axioms '+x+'\n' for x in m['exports'])).encode();data['HornRulesAudit.lean']=base64.b64encode(audit).decode();hashes['HornRulesAudit.lean']=sha(audit)
s=(B/'remote_next_lemmas7.py').read_text();oldpayload=zlib.compress(s.encode(),9);lines=s.splitlines(keepends=True)
for n in sorted(ast.parse(s).body,key=lambda n:n.lineno,reverse=True):
 if isinstance(n,ast.Assign) and getattr(n.targets[0],'id',None) in ('DATA','HASHES'):
  key=n.targets[0].id;lines[n.lineno-1:n.end_lineno]=[key+'='+repr(data if key=='DATA' else hashes)+'\n']
s=''.join(lines).replace("OUT=Path('C:/K215Proof/Champions20261113/next-lemmas7')","OUT=Path('C:/K215Proof/Champions20261113/next-lemmas9')");newpayload=zlib.compress(s.encode(),9);(B/'remote_next_lemmas9.py').write_text(s)
x=(B/'next-lemmas7-ssm.json').read_text().replace(base64.b64encode(oldpayload).decode(),base64.b64encode(newpayload).decode()).replace(sha(oldpayload),sha(newpayload)).replace('next-lemmas7','next-lemmas9');x=json.loads(x);x['Comment']='Exact EFA Horn proof extraction and empty-premise endpoint audit';(B/'next-lemmas9-ssm.json').write_text(json.dumps(x));(B/'next-lemmas9-inputs.json').write_text(json.dumps(hashes,indent=2)+'\n');print(json.dumps({'inputs':hashes,'request_bytes':(B/'next-lemmas9-ssm.json').stat().st_size}))
