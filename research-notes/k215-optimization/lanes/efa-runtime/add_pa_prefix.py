from pathlib import Path
import sys,json,hashlib
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE.parent/'formula-encoding/pa196-backend'))
import baseline as p
raw=(HERE/'efa20-left-inc6.sites.json').read_bytes();rows=json.loads(raw);t=p.s.tree(rows);new=(p.tree[0],(t,('CC',1)));nr=p.s.sites(new);offset=p.sp.size(p.tree[0]);g=p.s.graph_intervals(rows);gn=p.s.graph_intervals(nr);bad=[]
assert gn[offset+len(rows)]==[['identity'],[offset]]
for i,(effect,dest)in enumerate(g):
 want=[effect,[j+offset for j in dest]];got=gn[i+offset]
 normalized=[got[0],[offset if j==offset+len(rows) else j for j in got[1]]]
 if want!=normalized:bad.append([i,want,got])
print('offset',offset,'metrics',p.s.metrics(new),'CFGbad',bad[:20],len(bad))
if not bad:
 out=HERE/'efa20-pa-prefix.sites.json';data=p.s.compact(nr);out.write_bytes(data);(HERE/'pa-prefix.json').write_text(json.dumps({'source_sha256':hashlib.sha256(data).hexdigest(),'metrics':p.s.metrics(new),'offset':offset,'C0_cfg_preserved_modulo_identity_trampoline':True,'identity_trampoline_ordinal':offset+len(rows),'scope':'Retains unused PA source root0 as native runtime prefix; requires source admission and startup calibration.'},indent=2)+'\n')
