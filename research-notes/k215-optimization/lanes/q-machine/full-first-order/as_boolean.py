"""One fixed Boolean improvement, without changing the quantified theory."""
import hashlib
import itertools
import json
import as_baseline as b
import as_schema as schema

I,R,Q,E,N,Ex,Iff=b.I,b.R,b.Q,b.E,b.N,b.Ex,b.Iff

def rhs(x,y,z):
    return I(I(y,x),N(I(z,x)))

closed=Q('0',Q('1',Ex('2',Q('3',Iff(R('2','3'),
    rhs(R('0','1'),R('0','3'),E('3','1')))))))

def open_formula(a,c):
    u,v=R(a,c),E(a,c)
    return Ex(u,Q(v,Iff(R(u,v),rhs(R(a,c),R(a,v),E(v,c)))))

def main():
    imp=lambda p,q:not p or q
    for x,y,z in itertools.product((False,True),repeat=3):
        assert ((not x) and (y or z))==imp(imp(y,x),not imp(z,x))
    results={}
    for name,f in [('closed',closed),('schema-HD',open_formula('a','b')),
                   ('schema-DH',open_formula('b','a'))]:
        tree,tokens=schema.make(f)
        rows=b.s.sites(tree)
        raw=b.s.compact(rows)
        path=b.HERE/('as-boolean-'+name+'.sites.json')
        path.write_bytes(raw)
        results[name]={'source':str(path),'source_sha256':hashlib.sha256(raw).hexdigest(),
           'metrics':b.s.metrics(tree),'tokens':tokens,
           'formulas':[b.equality_repair,b.bundle(f)],'emitter_interval':[2258,len(rows)-154],
           'outside_instructions_checked':2412,'boolean_truth_cases':8,
           'scope':'Single proven Boolean identity; source/CFG price only.'}
    (b.HERE/'as-boolean-report.json').write_text(json.dumps(results,indent=2)+'\n')
    print(json.dumps({k:{a:v[a] for a in ('source_sha256','metrics','emitter_interval')} for k,v in results.items()}))

if __name__=='__main__':main()
