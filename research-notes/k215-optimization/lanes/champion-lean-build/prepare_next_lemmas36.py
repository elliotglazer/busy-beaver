from pathlib import Path
import base64, hashlib, json, re, zlib
R=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization')
B=R/'lanes/champion-lean-build'; P=B/'project'
sha=lambda b:hashlib.sha256(b).hexdigest()
request=json.loads((R/'lanes/q-machine/viable-alternative/q218-coverage-assembly-build-request.json').read_text())
for pin in request['input_pins']:
 assert sha((R/pin['path']).read_bytes())==pin['sha256'],pin['path']
new={}
for record in request['sources']:
 source=R/record['path']; data=source.read_bytes()
 assert sha(data)==record['sha256']
 text=data.decode('utf-8'); assert not any(ord(c)<32 and c not in '\r\n\t' for c in text)
 name='Q218/Coverage64/'+source.name
 dest=P/name; dest.parent.mkdir(parents=True,exist_ok=True)
 if dest.exists(): assert dest.read_bytes()==data
 else: dest.write_bytes(data)
 new[name]=data
original=(B/'remote_next_lemmas35.py').read_text(encoding='utf-8')
# No batch35 command was created; preserve its prepared package as history.
import ast
assignments={n.targets[0].id:ast.literal_eval(n.value) for n in ast.parse(original).body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id in ('DATA','HASHES')}
data=assignments['DATA']; hashes=assignments['HASHES']
for name,raw in new.items():
 data[name]=base64.b64encode(raw).decode(); hashes[name]=sha(raw)
for key,value in [('DATA',data),('HASHES',hashes)]:
 original=re.sub(r'^'+key+r'=.*$',lambda m:key+'='+repr(value),original,flags=re.M)
original=original.replace("OUT=Path('C:/K215Proof/Champions20261113/next-lemmas35')","OUT=Path('C:/K215Proof/Champions20261113/next-lemmas36')")
compile(original,'remote_next_lemmas36.py','exec')
for name,raw in [('remote_next_lemmas36.py',original.encode()),('next-lemmas36-inputs.json',(json.dumps(hashes,indent=2)+'\n').encode())]:
 path=B/name; assert not path.exists(); path.write_bytes(raw)
packed=zlib.compress(original.encode(),9); payload=base64.b64encode(packed).decode()
req=json.loads((B/'next-lemmas35-ssm.json').read_text()); req['Comment']='PRA original source indices and Q218 interval assembly; read-only queue34 status'
out='C:/K215Proof/Champions20261113/next-lemmas36'
commands=[c.replace('next-lemmas35','next-lemmas36') for c in req['Parameters']['commands']]
commands[2]=f"[IO.File]::WriteAllBytes('{out}/payload.zlib', [Convert]::FromBase64String('{payload}'))"
commands[3]=f"if ((Get-FileHash -LiteralPath '{out}/payload.zlib' -Algorithm SHA256).Hash.ToLowerInvariant() -ne '{sha(packed)}') {{ throw 'Payload hash mismatch' }}"
req['Parameters']['commands']=commands
raw=json.dumps(req,indent=2).encode(); path=B/'next-lemmas36-ssm.json'; assert not path.exists(); path.write_bytes(raw)
print(json.dumps({'status':'PREPARED_NOT_SUBMITTED','request_bytes':len(raw),'request_sha256':sha(raw),'sources':hashes,'supersedes_unsubmitted':35,'live_queue_handle':'01f64198-ed36-4ee2-bc71-3f0a1a3b0c38'}))