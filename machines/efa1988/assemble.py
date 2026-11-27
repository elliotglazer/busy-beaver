from pathlib import Path
import hashlib,json
HERE=Path(__file__).resolve().parent
# All publication inputs are already local. This script only refreshes their receipt.
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
p=HERE/'PROVENANCE.json'
data=json.loads(p.read_text())
data['new_table']='efa1988.tm'
data['table_sha256']=sha(HERE/data['new_table'])
data['source_spec_sha256']=sha(HERE/'source/spec.json')
data['ordinary_proof_files']={str(f.relative_to(HERE)).replace('\\','/'):sha(f) for f in (HERE/'ordinary-proof').iterdir() if f.is_file()}
p.write_text(json.dumps(data,indent=2)+'\n',encoding='utf8',newline='\n')
print(json.dumps(data,indent=2))