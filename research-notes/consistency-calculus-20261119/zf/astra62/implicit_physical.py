"""Replay arbitrary-register symbolic contracts, using the reviewed M6 executor."""
from pathlib import Path
from types import SimpleNamespace
import json,re,hashlib,sys,time
R=Path(__file__).resolve().parent
old=R.parent
stem='ax-implicit-mp'
upstream=Path('C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes')
sys.path.insert(0,str(upstream/'emitter-sharing'))
import source_language as s
meta=json.loads((R/(stem+'-receipt.json')).read_text())
baseNames={int(k):v for k,v in meta['base_names'].items()}
baseMap=json.loads((old/'mp-fallthrough206-receipt.json').read_text())['native_to_dense']
lit=(old/'baseline/ProofSources/M207/Literal.lean').read_text()
inverse=json.loads(re.search(r'def inverseTable : List Nat := (\[[^\n]+\])',lit)[1])
labels=[q for q in range(210) if q not in (126,178)]
dense2native={baseNames[v]:inverse[labels.index(int(k))] for k,v in baseMap.items() if v in baseNames}
def parse_table(p):
    return {(int(q),int(b)):(int(w),1 if d=='R' else -1,int(t)) for q,b,w,d,t in (v.split() for v in p.read_text().splitlines())}
T={(dense2native[q],b):(w,d,dense2native[t]) for (q,b),(w,d,t) in parse_table(R/(stem+'.tm')).items()}
ENTRY=dense2native[meta['decoder_entry']];HALT=dense2native[meta['states']]
physical=[6,2,0,4,3,7,8,5,1]
rt={'b':SimpleNamespace(T=T)}
executor=(upstream/'formula-encoding/pa196-backend/runtime_footprint.py').read_text().split('def decode_prefix')[0].replace('import baseline as b','')
exec(executor,rt)
BIT,RUN,BOX,NONE,step,norm,normL=[rt[k] for k in ('BIT','RUN','BOX','NONE','step','norm','normL')]
code=(old/'check_mp_fallthrough.py').read_text().split('import source_language as s\n')[1].split("oracle=json.loads")[0]
exec(code)
oracle=json.loads((upstream/'formula-encoding/pa196-backend/native-box-protected-rows.json').read_text())['rows']
bad=[r for r in oracle if T.get((r['q'],r['read']))!=(r['write'],r['direction'],r['target'])]
runtime['oracle_mismatches']=len(bad)
cov=used_rows | {(r['q'],r['read']) for r in oracle}
runtime['free_rows']=[[q,b] for q,b in parse_table(R/(stem+'.tm')) if (dense2native[q],b) not in cov]
runtime['source_sha256']=meta['source_sha256'];runtime['table_sha256']=meta['sha256']
(R/(stem+'-physical.json')).write_text(json.dumps(runtime,indent=2))
print(runtime)

