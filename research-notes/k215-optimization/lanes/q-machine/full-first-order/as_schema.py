"""Price full-FOL reset/adjunction as an open schema with computed binders."""
import hashlib
import json
import as_baseline as base

HERE, pa, s, sp = base.HERE, base.pa, base.s, base.sp
I, R, Q, E = base.I, base.R, base.Q, base.E
N, Ex, And, Or, Iff = base.N, base.Ex, base.And, base.Or, base.Iff

def reset(a, b):
    u, v = R(a, b), E(a, b)
    rhs = And(N(R(a, b)), Or(R(a, v), E(v, b)))
    return Ex(u, Q(v, Iff(R(u, v), rhs)))

def numeric_label(a, env):
    if isinstance(a, str):
        return env[a] if a in env else int(a)
    op, x, y = a
    x, y = numeric_label(x, env), numeric_label(y, env)
    return 4 * ((x+y)*(x+y+1)//2+y) + {'R':1, 'E':3}[op]

def free_labels(f, env):
    if isinstance(f, str):
        assert f == 'F'
        return set()
    op, a, b = f
    if op in ('R', 'E'):
        return {numeric_label(a,env), numeric_label(b,env)}
    if op == 'Q':
        return free_labels(b,env) - {numeric_label(a,env)}
    return free_labels(a,env) | free_labels(b,env)

def make(theory):
    formulas = [base.equality_repair, base.bundle(theory)]
    tokens = [t for f in formulas for t in pa.postfix(f)]
    emitter = base.balanced([base.mac[t] for t in tokens])
    tree = sp.apply_closed_splices(pa.tree, {(2258,3658):emitter})
    rows = s.sites(tree)
    before, after = s.graph_intervals(pa.rows), s.graph_intervals(rows)
    assert after == s.graph_arithmetic(rows)[0]
    delta = len(rows)-len(pa.rows)
    def remap(i):
        return i if i<2258 else i+delta if i>=3658 else 2258
    for i in list(range(2258))+list(range(3658,len(pa.rows))):
        j=remap(i)
        assert pa.rows[i][1:]==rows[j][1:]
        assert before[i][0]==after[j][0]
        assert [remap(k) for k in before[i][1]]==after[j][1]
    return tree,tokens

def main():
    out={}
    for name,a,b in [('DH','b','a'),('HD','a','b')]:
        f=reset(a,b)
        for x in range(16):
            for y in range(16):
                env={a:x,b:y,'c':37}
                u=numeric_label(R(a,b),env)
                v=numeric_label(E(a,b),env)
                assert u>max(x,y) and v>max(x,y) and u!=v
                assert free_labels(f,env)=={x,y}
        tree,tokens=make(f)
        rows=s.sites(tree)
        raw=s.compact(rows)
        path=HERE/('as-schema-'+name+'.sites.json')
        path.write_bytes(raw)
        out[name]={'source':str(path),'source_sha256':hashlib.sha256(raw).hexdigest(),
                   'metrics':s.metrics(tree),'formulas':[base.equality_repair,base.bundle(f)],
                   'tokens':tokens,'emitter_interval':[2258,len(rows)-154],
                   'outside_instructions_checked':2412,'fresh_label_cases':256,
                   'formula':'exists u forall v [R(u,v) iff (~R(a,b) and (R(a,v) or E(v,b)))]',
                   'u':'R(a,b)=4pair(a,b)+1','v':'E(a,b)=4pair(a,b)+3',
                   'schema_parameter_roles':[a,b],'outer_universals_omitted':2,
                   'GEN_rho8_six_heads_MP_and_guard_retained':True,
                   'scope':'Exact source/CFG and binder-freshness checks; no table allocated.'}
    (HERE/'as-schema-report.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:{a:v[a] for a in ('source_sha256','metrics','emitter_interval')} for k,v in out.items()}))

if __name__=='__main__':main()
