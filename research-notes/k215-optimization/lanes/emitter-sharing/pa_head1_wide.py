from pathlib import Path
import sys,json,hashlib
HERE=Path(__file__).resolve().parent;P=HERE.parent/'formula-encoding/pa196-backend';sys.path.insert(0,str(P))
import baseline as e
from pa_word_dp import optimize
from pa_retention import examine
base=e.s.tree(json.loads((P/'pa-round2-0-0-h5swap.json').read_text()));reports=[]
for label in ['control','contra-acb','dual-bac','dual-cab']:
 src=base if label=='control'else e.s.tree(json.loads((P/f'pa-round2-0-0-h5swap-h1-{label}.json').read_text()))
 tokens=tuple(k for k,a,b in e.tokenize(src,291,1085));t=optimize(base,291,1085,tokens,width=3);rows=e.s.sites(t)
 assert e.flat(t)==e.flat(src) and e.s.graph_intervals(rows)==e.s.graph_intervals(e.s.sites(src))
 p=HERE/f'pa-h1-wide-{label}.json';raw=e.s.compact(rows);p.write_bytes(raw);r=examine(p);r['sha256']=hashlib.sha256(raw).hexdigest();reports.append(r);print(json.dumps({k:r[k]for k in ['source','metrics','new_roles','fixed_states']}),flush=True)
 (HERE/'pa-h1-wide-result.json').write_text(json.dumps(reports,indent=2)+'\n')
