"""Plain full-first-order adjunction, using native global irreflexivity.

The domain of raw supersets of an arbitrary parameter interprets ordinary
AS, with the parameter as empty set. This is not a ground-calculus shortcut.
"""
from pathlib import Path
import hashlib
import json
import sys
import time

HERE=Path(__file__).resolve().parent
QDIR=HERE.parent
LANES=QDIR.parent
sys.path[:0]=[str(QDIR/'full-first-order'),str(LANES/'formula-encoding')]
import as_baseline as b
import word_dp

I,R,Q,E,N,Ex,And,Or,Iff=b.I,b.R,b.Q,b.E,b.N,b.Ex,b.And,b.Or,b.Iff
a,z='a','b'
u,v=R(a,z),E(a,z)
adjunction=Ex(u,Q(v,Iff(R(u,v),Or(R(a,v),E(v,z)))))
empty=Ex('1',Q('2',N(R('1','2'))))

def make(include_empty):
    formulas=[b.equality_repair]+([empty]if include_empty else[])+[b.bundle(adjunction)]
    tok=[t for f in formulas for t in b.pa.postfix(f)]
    emit=b.balanced([b.mac[t]for t in tok])
    tree=b.sp.apply_closed_splices(b.pa.tree,{(2258,3658):emit})
    return formulas,tok,tree,b.sp.size(emit)

def check(tree,tok):
    rows=b.s.sites(tree)
    cfg=b.s.graph_intervals(rows)
    assert cfg==b.s.graph_arithmetic(rows)[0]
    canonical=b.sp.apply_closed_splices(b.pa.tree,{(2258,3658):b.sp.serial([b.mac[t]for t in tok])})
    assert b.pa.flat(tree)==b.pa.flat(canonical)
    assert cfg==b.s.graph_intervals(b.s.sites(canonical))
    old=b.s.graph_intervals(b.pa.rows)
    delta=len(rows)-len(b.pa.rows)
    def mp(i):return i if i<2258 else i+delta if i>=3658 else 2258
    for i in list(range(2258))+list(range(3658,len(b.pa.rows))):
        j=mp(i)
        assert rows[j][1:]==b.pa.rows[i][1:]
        assert cfg[j][0]==old[i][0]and cfg[j][1]==[mp(k)for k in old[i][1]]
    return rows

def main():
    assert b.s.metrics(b.pa.tree)['dag_nodes']==182
    assert hashlib.sha256(b.s.compact(b.pa.rows)).hexdigest()=='7204b25d70f0bc6fbc5fbb19d0ccdcb3fa88f9d63fa3610ca0b1c950617d34f9'
    word_dp.e.mac=b.mac
    results={}
    for name,include_empty in [('plain-adjunction',False),('adjunction-plus-empty',True)]:
        formulas,tok,tree,length=make(include_empty)
        raw_metrics=b.s.metrics(tree)
        started=time.monotonic()
        final=word_dp.optimize(tree,2258,2258+length,tok,width=1,zero_bound=6)
        rows=check(final,tok)
        raw=b.s.compact(rows)
        path=HERE/(name+'.sites.json');path.write_bytes(raw)
        results[name]={'status':'SOURCE_PRICE_ONLY','source':str(path),
          'source_sha256':hashlib.sha256(raw).hexdigest(),'raw_metrics':raw_metrics,
          'metrics':b.s.metrics(final),'emitter_interval':[2258,2258+length],
          'formulas':formulas,'tokens':tok,'heads_above_saved_top':10 if include_empty else 9,
          'pop_shifts':12 if include_empty else 11,'push_shifts':10 if include_empty else 9,
          'discard_shifts':11 if include_empty else 10,'outside_instructions_checked':2412,
          'seconds':time.monotonic()-started,
          'scope':'Full first-order seven-head calculus retained; AS interpretation uses nativeIRR. No allocation, runtime or kernel claim.'}
        print(json.dumps({k:results[name][k]for k in ('source_sha256','raw_metrics','metrics','emitter_interval','seconds')}),flush=True)
    (HERE/'adjunction-price-report.json').write_text(json.dumps(results,indent=2)+'\n')

if __name__=='__main__':main()
