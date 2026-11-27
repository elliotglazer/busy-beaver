from pathlib import Path
import sys,json,hashlib
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE.parent/'formula-encoding/pa196-backend'))
import baseline as p
src=HERE/'allocation-pa-prefix-v2/candidate.native.tm';T=p.b.read_table(src.read_bytes().replace(b'#! start 74\n',b'#! start 0\n',1))
assert T[721,1]==(0,-1,16)
mp=json.loads((HERE/'allocation-pa-prefix-v2/prefix-map.json').read_text());rows=json.loads((HERE/'efa20-pa-prefix.sites.json').read_text())
uses=[(i,path,op,arg)for i,(path,op,arg)in enumerate(rows)if mp[path[:-1]]==721 and path[-1]=='1']
assert all(op=='CC'and arg==2 and path.endswith('101')for i,path,op,arg in uses)
T[721,1]=(0,-1,10)
out=HERE/'efa20-cc2-corrected.native.tm';out.write_bytes(p.b.table_bytes(T,start=74))
(HERE/'cc2-repair.json').write_text(json.dumps({'old_row':[721,1,0,-1,16],'new_row':[721,1,0,-1,10],'source_uses':uses,'source_sha256':hashlib.sha256((HERE/'efa20-pa-prefix.sites.json').read_bytes()).hexdigest(),'table_sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'scope':'Uses the original q108/1 CC2 action for the proven 101 suffix; complete runtime replay follows.'},indent=2)+'\n')
