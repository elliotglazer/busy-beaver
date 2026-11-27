"""Bounded exact-source price for proved Boolean equivalents of ADJ."""
import hashlib,json,time
from pathlib import Path
import price_adjunction as base
b=base.b
HERE=Path(__file__).resolve().parent
rows_json=json.loads((HERE.parents[1]/'k-schema/viable-alternative/adjunction-boolean.json').read_text())
sym=b.I(b.E('a','b'),b.E('b','a'))
u,v=b.R('a','b'),b.E('a','b')
env={'X':b.R(u,v),'Y':b.R('a',v),'Z':b.E(v,'b'),'F':'F'}
def sub(f):return env.get(f,f)if isinstance(f,str)else tuple(sub(x)for x in f)
def main():
    results={}
    for name in('standard','eight','factored'):
        started=time.monotonic()
        matrix=sub(rows_json[name]['ast'])
        theory=b.Ex(u,b.Q(v,matrix));forms=[sym,b.bundle(theory)]
        tok=[t for f in forms for t in b.pa.postfix(f)]
        emit=b.balanced([b.mac[t]for t in tok]);tree=b.sp.apply_closed_splices(b.pa.tree,{(2258,3658):emit})
        base.word_dp.e.mac=b.mac
        final=base.word_dp.optimize(tree,2258,2258+b.sp.size(emit),tok,width=1,zero_bound=6)
        rows=b.s.sites(final);cfg=b.s.graph_intervals(rows)
        canonical=b.sp.apply_closed_splices(b.pa.tree,{(2258,3658):b.sp.serial([b.mac[t]for t in tok])})
        assert b.pa.flat(final)==b.pa.flat(canonical)
        assert cfg==b.s.graph_intervals(b.s.sites(canonical))==b.s.graph_arithmetic(rows)[0]
        old=b.s.graph_intervals(b.pa.rows);delta=len(rows)-len(b.pa.rows)
        def mp(i):return i if i<2258 else i+delta if i>=3658 else 2258
        for i in list(range(2258))+list(range(3658,len(b.pa.rows))):
            j=mp(i);assert rows[j][1:]==b.pa.rows[i][1:]
            assert cfg[j][0]==old[i][0]and cfg[j][1]==[mp(k)for k in old[i][1]]
        raw=b.s.compact(rows);sha=hashlib.sha256(raw).hexdigest()
        if name=='standard':assert sha=='876a1240eda1971b75ae4f35fd108d0fae0d6b41c11867930cbd2d0ce6b95a58'
        else:(HERE/('boolean-'+name+'.sites.json')).write_bytes(raw)
        results[name]={'source_sha256':sha,'metrics':b.s.metrics(final),'outside_instructions_checked':2412,'elapsed_seconds':time.monotonic()-started,'theory':theory,'status':'EXACT_SOURCE_PRICE_ONLY'}
        print(json.dumps({k:results[name][k]for k in('metrics','source_sha256','elapsed_seconds')}),flush=True)
    (HERE/'boolean-price-report.json').write_text(json.dumps(results,indent=2)+'\n')
if __name__=='__main__':main()
