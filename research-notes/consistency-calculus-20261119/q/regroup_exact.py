"""Bounded sharing search on Q218's unchanged emitter word and control graph."""
from pathlib import Path
import hashlib, json, sys, time, types
OUT=Path(__file__).resolve().parent
REF=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes\q-machine\viable-alternative')
sys.path.insert(0,str(REF))
# The old DP imports an unrelated K215 experiment whose moved data are unused
# here. Supply exactly the five attributes word_dp consumes from the actual
# Q/PA backend, avoiding any mutation of the old source tree.
sys.path.insert(0,str(REF.parent/'full-first-order'))
import as_baseline
sys.modules['encoding_experiment']=types.SimpleNamespace(s=as_baseline.s,sp=as_baseline.sp,
    mac=as_baseline.mac,flat=as_baseline.pa.flat)
import price_adjunction as base
b=base.b
source=REF/'q-full218/source.sites.json'
raw=source.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
original=b.s.tree(json.loads(raw))
sym=b.I(b.E('a','b'),b.E('b','a'))
u=b.E('a','b'); v=b.R('a','b')
X,Y,Z=b.R(u,v),b.R('a',v),b.E(v,'b')
theory=b.Ex(u,b.Q(v,b.And(b.I(b.I(Y,Z),X),b.I(X,b.I(Y,Z)))))
bundle=b.N(b.I(theory,b.I(b.eq_vac,b.N(b.mem_vac))))
tokens=[t for f in (sym,bundle) for t in b.pa.postfix(f)]
end=2258+sum(b.sp.size(b.mac[t]) for t in tokens)
assert end==len(b.s.sites(original))-154
base.check(original,tokens)
base.word_dp.e.mac=b.mac
results=[]
for width in (2,3):
    start=time.monotonic()
    try:
        tree=base.word_dp.optimize(original,2258,end,tokens,width=width,zero_bound=6)
        rows=base.check(tree,tokens)
        # This is a check of every expanded source instruction and every edge,
        # not a bounded register-value test.
        assert b.pa.flat(tree)==b.pa.flat(original)
        assert b.s.graph_intervals(rows)==b.s.graph_intervals(b.s.sites(original))
        encoded=b.s.compact(rows)
        filename=f'q218-exact-width{width}.sites.json'
        (OUT/filename).write_bytes(encoded)
        result=dict(width=width,source=filename,sha256=hashlib.sha256(encoded).hexdigest(),
                    metrics=b.s.metrics(tree),same_word_and_control_graph=True,
                    status='SOURCE_EQUIVALENT',seconds=time.monotonic()-start)
    except (RuntimeError,ValueError) as ex:
        result=dict(width=width,status='BOUNDED_STOP',error=str(ex),seconds=time.monotonic()-start)
    results.append(result)
    print(json.dumps(result),flush=True)
(OUT/'regroup-exact.json').write_text(json.dumps(results,indent=2)+'\n')
