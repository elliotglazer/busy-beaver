"""One bounded parenthesization experiment on the Q emitter only."""
import json,time
from pathlib import Path
import q_emitter as q
import word_dp
q.e.mac=q.mac
words=[t for _,f in q.axioms for t in q.tokens(f)]
base=q.balance([q.mac[t] for t in words]);started=time.monotonic()
result={'baseline':q.s.metrics(base),'scope':'emitter only; no outer search loop or physical machine'}
try:
    best=word_dp.optimize(base,0,len(q.s.sites(base)),words,width=1,zero_bound=6)
except (RuntimeError,ValueError) as err:
    result.update(status='BOUNDED_SEARCH_NO_RESULT',reason=str(err))
else:
    result.update(status='CANDIDATE_SOURCE',metrics=q.s.metrics(best))
    Path(__file__).with_name('q-emitter-optimized.json').write_bytes(q.s.compact(q.s.sites(best)))
result['seconds']=time.monotonic()-started
Path(__file__).with_name('q-emitter-optimization.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result))
