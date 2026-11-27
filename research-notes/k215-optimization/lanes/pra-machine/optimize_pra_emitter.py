"""Bounded PRA emitter parenthesization experiment; no proof compilation."""
import json,time
from pathlib import Path
import pra_emitter as p
import word_dp
p.e.mac=p.mac
words=[t for _,f in p.axioms13 for t in p.tokens(f)]
base=p.balance([p.mac[t] for t in words]);started=time.monotonic()
result={'baseline':p.s.metrics(base),'scope':'13-axiom PRA emitter only; no search loop or physical TM'}
best=word_dp.optimize(base,0,len(p.s.sites(base)),words,width=1,zero_bound=6)
result.update(status='CANDIDATE_SOURCE',metrics=p.s.metrics(best),seconds=time.monotonic()-started)
Path(__file__).with_name('pra-emitter-optimized.json').write_bytes(p.s.compact(p.s.sites(best)))
Path(__file__).with_name('pra-emitter-optimization.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result,indent=2))
