"""Price two FULL source candidates before attempting missing native proof.

These are deliberately NOT accepted Q calculi. The missing theorem is a
native derivation of the equality/quantifier interface without extra SYM.
This pricing experiment can reject an avenue on cost before proof investment.
"""
from pathlib import Path
import hashlib,json,sys,time,types
OUT=Path(__file__).resolve().parent
REF=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes\q-machine\viable-alternative')
sys.path[:0]=[str(REF),str(REF.parent/'full-first-order')]
import as_baseline
sys.modules['encoding_experiment']=types.SimpleNamespace(s=as_baseline.s,sp=as_baseline.sp,mac=as_baseline.mac,flat=as_baseline.pa.flat)
import price_adjunction as base
b=base.b;base.word_dp.e.mac=b.mac
results=[]
for orientation in ('original','reversed'):
    u=b.E('a','b');v=b.R('a','b')
    X,Y=b.R(u,v),b.R('a',v)
    point=b.E(v,'b') if orientation=='original' else b.E('b',v)
    theory=b.Ex(u,b.Q(v,b.And(b.I(b.I(Y,point),X),b.I(X,b.I(Y,point)))))
    bundle=b.N(b.I(theory,b.I(b.eq_vac,b.N(b.mem_vac))))
    tokens=list(b.pa.postfix(bundle))
    emitter=b.balanced([b.mac[t] for t in tokens])
    tree=b.sp.apply_closed_splices(b.pa.tree,{(2258,3658):emitter})
    start=time.monotonic()
    tree=base.word_dp.optimize(tree,2258,2258+b.sp.size(emitter),tokens,width=2,zero_bound=6)
    rows=base.check(tree,tokens)
    raw=b.s.compact(rows);filename=f'cadj-no-sym-{orientation}.sites.json'
    (OUT/filename).write_bytes(raw)
    result=dict(status='COST_PROBE_MISSING_NATIVE_SEMANTIC_ADAPTER',orientation=orientation,
        source=filename,sha256=hashlib.sha256(raw).hexdigest(),metrics=b.s.metrics(tree),
        seconds=time.monotonic()-start,heads_above_saved_top=8,formula=bundle,
        warning='No equality interface proof; no ordinary-Q internal iff. Not an accepted consistency machine.')
    results.append(result);print(json.dumps({k:v for k,v in result.items() if k!='formula'}),flush=True)
(OUT/'cadj-no-sym-price.json').write_text(json.dumps(results,indent=2)+'\n')
