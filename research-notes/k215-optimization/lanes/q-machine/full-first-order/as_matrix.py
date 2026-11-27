"""Price one truth-table-verified complete reset matrix identity."""
import hashlib
import itertools
import json
import as_baseline as b
import as_schema as schema

I,R,Q,E,N,Ex=b.I,b.R,b.Q,b.E,b.N,b.Ex

def matrix(p,x,y,z):
    u,v=I(y,x),I(z,x)
    return I(I(p,u),I(I(p,v),N(I(u,I(v,p)))))

closed=Q('0',Q('1',Ex('2',Q('3',matrix(R('2','3'),R('0','1'),R('0','3'),E('3','1'))))))

def open_formula(a,c):
    u,v=R(a,c),E(a,c)
    return Ex(u,Q(v,matrix(R(u,v),R(a,c),R(a,v),E(v,c))))

def main():
    imp=lambda p,q:not p or q
    for p,x,y,z in itertools.product((False,True),repeat=4):
        u,v=imp(y,x),imp(z,x)
        new=imp(imp(p,u),imp(imp(p,v),not imp(u,imp(v,p))))
        assert new==(p==((not x)and(y or z)))
    results={}
    for name,f in [('closed',closed),('schema-HD',open_formula('a','b'))]:
        tree,tokens=schema.make(f)
        rows=b.s.sites(tree)
        raw=b.s.compact(rows)
        path=b.HERE/('as-matrix-'+name+'.sites.json')
        path.write_bytes(raw)
        results[name]={'source':str(path),'source_sha256':hashlib.sha256(raw).hexdigest(),
           'metrics':b.s.metrics(tree),'tokens':tokens,
           'formulas':[b.equality_repair,b.bundle(f)],'emitter_interval':[2258,len(rows)-154],
           'outside_instructions_checked':2412,'boolean_truth_cases':16,
           'scope':'Exact complete reset-matrix identity; source/CFG price only.'}
    (b.HERE/'as-matrix-report.json').write_text(json.dumps(results,indent=2)+'\n')
    print(json.dumps({k:{a:v[a] for a in ('source_sha256','metrics','emitter_interval')} for k,v in results.items()}))

if __name__=='__main__':main()
