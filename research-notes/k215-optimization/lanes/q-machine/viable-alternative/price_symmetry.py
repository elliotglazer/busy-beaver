"""Bounded conditional price: replace outgoing equality by symmetry only.

The intended interpretation is through neighborhood equality, not a claim
that primitive E becomes reflexive/transitive. The finite AS supplier is
being independently proved; no allocation is authorized by this script.
"""
import hashlib
import json
import time
import price_adjunction as original
import price_fixed_binders as fixed

b=original.b
symmetry=b.I(b.E('a','b'),b.E('b','a'))

def main():
    results={}
    for name,f,mac in [('computed-binders',original.adjunction,b.mac),
                       ('fixed-binders',fixed.formula,fixed.mac)]:
        forms=[symmetry,b.bundle(f)]
        tok=[t for form in forms for t in b.pa.postfix(form)]
        emitter=b.balanced([mac[t]for t in tok])
        tree=b.sp.apply_closed_splices(b.pa.tree,{(2258,3658):emitter})
        raw_metrics=b.s.metrics(tree)
        original.word_dp.e.mac=mac
        started=time.monotonic()
        final=original.word_dp.optimize(tree,2258,2258+b.sp.size(emitter),tok,width=1,zero_bound=6)
        rows=b.s.sites(final);cfg=b.s.graph_intervals(rows)
        canonical=b.sp.apply_closed_splices(b.pa.tree,{(2258,3658):b.sp.serial([mac[t]for t in tok])})
        assert b.pa.flat(final)==b.pa.flat(canonical)
        assert cfg==b.s.graph_intervals(b.s.sites(canonical))==b.s.graph_arithmetic(rows)[0]
        old=b.s.graph_intervals(b.pa.rows);delta=len(rows)-len(b.pa.rows)
        def mp(i):return i if i<2258 else i+delta if i>=3658 else 2258
        for i in list(range(2258))+list(range(3658,len(b.pa.rows))):
            j=mp(i)
            assert rows[j][1:]==b.pa.rows[i][1:]
            assert cfg[j][0]==old[i][0]and cfg[j][1]==[mp(k)for k in old[i][1]]
        raw=b.s.compact(rows);path=original.HERE/('symmetry-'+name+'.sites.json');path.write_bytes(raw)
        results[name]={'status':'CONDITIONAL_SYMMETRY_SOURCE_PRICE','source':str(path),
          'source_sha256':hashlib.sha256(raw).hexdigest(),'raw_metrics':raw_metrics,
          'metrics':b.s.metrics(final),'emitter_interval':[2258,len(rows)-154],
          'forms':forms,'tokens':tok,'heads_above_saved_top':9,
          'outside_instructions_checked':2412,'seconds':time.monotonic()-started,
          'scope':'Source/CFG price only. Neighborhood-equality AS axiom supplier must be proved; no claim of primitive-E equivalence laws, no allocation.'}
        print(json.dumps({k:results[name][k]for k in ('status','source_sha256','raw_metrics','metrics','seconds')}),flush=True)
    (original.HERE/'symmetry-price-report.json').write_text(json.dumps(results,indent=2)+'\n')

if __name__=='__main__':main()
