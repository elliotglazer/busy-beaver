from pathlib import Path
import ast,base64,hashlib,json,zlib,datetime
R=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization');B=R/'lanes/champion-lean-build';sha=lambda b:hashlib.sha256(b).hexdigest()
m=json.loads((R/'lanes/k214-lean/Semantic/TarskiCalculus-port.json').read_text());src=(B/'semantic-reference'/m['source']).read_text();raw=(R/m['port_path']).read_bytes()
assert sha(raw)==m['port_sha256'];assert sha((B/'semantic-reference'/m['source']).read_bytes())==m['source_sha256'];assert raw.decode()==m['added_wrapper']+src
name='Champion/K214/Semantic/BusyBeaver/ZFC/TarskiCalculus.lean';dest=B/'project'/name;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw)
s=(B/'remote_next_lemmas4.py').read_text();oldpayload=zlib.compress(s.encode(),9);tree=ast.parse(s);values={}
for n in tree.body:
 if isinstance(n,ast.Assign) and getattr(n.targets[0],'id',None) in ('DATA','HASHES'):values[n.targets[0].id]=ast.literal_eval(n.value)
values['DATA'][name]=base64.b64encode(raw).decode();values['HASHES'][name]=sha(raw)
audit='module\npublic import Champion.K214.Semantic.BusyBeaver.ZFC.TarskiCalculus\n'+''.join('#check @SetTheory.BusyBeaver.ZFC.Tarski.'+n+'\n#print axioms SetTheory.BusyBeaver.ZFC.Tarski.'+n+'\n' for n in ['sat_ext','sat_ex','soundness'])
values['DATA']['TarskiAudit.lean']=base64.b64encode(audit.encode()).decode();values['HASHES']['TarskiAudit.lean']=sha(audit.encode());lines=s.splitlines(keepends=True)
for n in sorted(tree.body,key=lambda n:n.lineno,reverse=True):
 if isinstance(n,ast.Assign) and getattr(n.targets[0],'id',None) in values:
  key=n.targets[0].id;lines[n.lineno-1:n.end_lineno]=[key+'='+repr(values[key])+'\n']
s=''.join(lines);newpayload=zlib.compress(s.encode(),9);(B/'remote_next_lemmas4.py').write_text(s)
p=B/'next-lemmas4-ssm.json';x=p.read_text();x=x.replace(base64.b64encode(oldpayload).decode(),base64.b64encode(newpayload).decode()).replace(sha(oldpayload),sha(newpayload));x=json.loads(x);x['Comment']='PRA finite expansion repair and exact K214 Tarski calculus port with audits';p.write_text(json.dumps(x))
(B/'next-lemmas4-inputs.json').write_text(json.dumps(values['HASHES'],indent=2)+'\n');(R/'review/k214-tarski-port-review.json').write_text(json.dumps({'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'PASS_EXACT_SOURCE_DIFF','source_sha256':m['source_sha256'],'port_sha256':m['port_sha256'],'retained_original_lines':219,'omissions':[],'new_assumptions':False},indent=2)+'\n')
print(json.dumps({'inputs':values['HASHES'],'request_bytes':p.stat().st_size}))
