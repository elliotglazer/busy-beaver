from pathlib import Path
import ast,base64,hashlib,json,zlib
R=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization');B=R/'lanes/champion-lean-build';sha=lambda b:hashlib.sha256(b).hexdigest()
name='Champion/PRA243/Proof/ContextExpansion.lean';raw=(R/'lanes/pra-lean/Proof/ContextExpansion.lean').read_bytes();assert sha(raw)=='baeb40bc2d3dbb2235df66a64210f838917a589443ae5e6b5b520cd2d0ef3193';dest=B/'project'/name;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw)
s=(B/'remote_next_lemmas5.py').read_text();oldpayload=zlib.compress(s.encode(),9);tree=ast.parse(s);vals={}
for n in tree.body:
 if isinstance(n,ast.Assign) and getattr(n.targets[0],'id',None) in ('DATA','HASHES'):vals[n.targets[0].id]=ast.literal_eval(n.value)
vals['DATA'][name]=base64.b64encode(raw).decode();vals['HASHES'][name]=sha(raw)
audit='module\npublic import Champion.PRA243.Proof.ContextExpansion\n'+''.join('#check @PRA243.Herbrand.ContextExpansion.'+n+'\n#print axioms PRA243.Herbrand.ContextExpansion.'+n+'\n' for n in ['merge_dominates','and_rule','and_valid'])
vals['DATA']['PRAContextAudit.lean']=base64.b64encode(audit.encode()).decode();vals['HASHES']['PRAContextAudit.lean']=sha(audit.encode());lines=s.splitlines(keepends=True)
for n in sorted(tree.body,key=lambda n:n.lineno,reverse=True):
 if isinstance(n,ast.Assign) and getattr(n.targets[0],'id',None) in vals:
  key=n.targets[0].id;lines[n.lineno-1:n.end_lineno]=[key+'='+repr(vals[key])+'\n']
s=''.join(lines).replace('cache_sources=[',"cache_sources=[\n ('Champion/PRA243/Proof/FiniteExpansion',Path('C:/K215Proof/Champions20261113/next-lemmas4'),'e8b9912edb4b158a78b6490553c2b7d1ab8f5201c7c375324c395c95b843826d'),")
newpayload=zlib.compress(s.encode(),9);(B/'remote_next_lemmas5.py').write_text(s)
p=B/'next-lemmas5-ssm.json';x=p.read_text().replace(base64.b64encode(oldpayload).decode(),base64.b64encode(newpayload).decode()).replace(sha(oldpayload),sha(newpayload));x=json.loads(x);x['Comment']='EFA identity, K214 Kalmar, PRA context merge, exact type and axiom audits';p.write_text(json.dumps(x));(B/'next-lemmas5-inputs.json').write_text(json.dumps(vals['HASHES'],indent=2)+'\n')
print(json.dumps({'inputs':vals['HASHES'],'request_bytes':p.stat().st_size}))
