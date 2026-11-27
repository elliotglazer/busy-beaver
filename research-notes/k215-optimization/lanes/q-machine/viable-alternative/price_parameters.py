"""Three independent parameter permutations of the full-ADJ source."""
import hashlib,json,time
import price_adjunction as b0
b=b0.b;H=b0.HERE

def swap(x):
    if isinstance(x,str):return {'a':'b','b':'a'}.get(x,x)
    return tuple(swap(t)for t in x)

def main():
    results={}
    for hs,ts in((0,0),(1,0),(0,1),(1,1)):
        sym=b.I(b.E('a','b'),b.E('b','a'));f=b0.adjunction
        forms=[swap(sym)if hs else sym,b.bundle(swap(f)if ts else f)]
        tok=[t for form in forms for t in b.pa.postfix(form)]
        emit=b.balanced([b.mac[t]for t in tok]);tree=b.sp.apply_closed_splices(b.pa.tree,{(2258,3658):emit})
        b0.word_dp.e.mac=b.mac;start=time.monotonic()
        final=b0.word_dp.optimize(tree,2258,2258+b.sp.size(emit),tok,width=1,zero_bound=6)
        rows=b.s.sites(final);g=b.s.graph_intervals(rows)
        canonical=b.sp.apply_closed_splices(b.pa.tree,{(2258,3658):b.sp.serial([b.mac[t]for t in tok])})
        assert b.pa.flat(final)==b.pa.flat(canonical)
        assert g==b.s.graph_intervals(b.s.sites(canonical))==b.s.graph_arithmetic(rows)[0]
        old=b.s.graph_intervals(b.pa.rows);delta=len(rows)-len(b.pa.rows)
        def mp(i):return i if i<2258 else i+delta if i>=3658 else 2258
        for i in list(range(2258))+list(range(3658,len(b.pa.rows))):
            j=mp(i);assert rows[j][1:]==b.pa.rows[i][1:]
            assert g[j][0]==old[i][0]and g[j][1]==[mp(k)for k in old[i][1]]
        raw=b.s.compact(rows);sha=hashlib.sha256(raw).hexdigest();name=f'{hs}{ts}'
        if name=='00':assert sha=='876a1240eda1971b75ae4f35fd108d0fae0d6b41c11867930cbd2d0ce6b95a58'
        else:(H/('parameters-'+name+'.sites.json')).write_bytes(raw)
        results[name]={'source_sha256':sha,'metrics':b.s.metrics(final),'seconds':time.monotonic()-start,'outside_instructions_checked':2412,'status':'EXACT_SOURCE_PRICE_ONLY','proof':'Independent swap of universal parameters in symmetry head or ADJ schema; inverse is the same swap. Vacuity antecedents retained unchanged.'}
        print(json.dumps({'name':name,**results[name]}),flush=True)
    (H/'parameter-price-report.json').write_text(json.dumps(results,indent=2)+'\n')
if __name__=='__main__':main()
