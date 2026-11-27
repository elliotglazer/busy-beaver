"""Bounded word reassociation of the complete Q machine's axiom emitter."""
from pathlib import Path
import json,time,hashlib
import q_merged_predecessor as m
import word_dp
word_dp.e.mac=m.mac
start=time.monotonic()
source=word_dp.optimize(m.source,401,401+len(m.d.flat(m.emitter)),m.tokens,width=1,zero_bound=6)
rows=m.s.sites(source);cfg,checks=m.s.graph_arithmetic(rows)
assert cfg==m.s.graph_intervals(rows)
assert cfg==m.s.graph_intervals(m.s.sites(m.source))
raw=(json.dumps(rows,separators=(',',':'))+'\n').encode('ascii')
report={'status':'COMPLETE_SOURCE_REASSOCIATION_WITH_IDENTICAL_REGISTER_CFG',
 'before':m.s.metrics(m.source),'after':m.s.metrics(source),
 'source_sha256':hashlib.sha256(raw).hexdigest(),'seconds':time.monotonic()-start,
 'scope':'No binary table has been compiled or verified.'}
root=Path(__file__).parent
(root/'q-merged-optimized.sites.json').write_bytes(raw)
(root/'q-merged-optimized.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
