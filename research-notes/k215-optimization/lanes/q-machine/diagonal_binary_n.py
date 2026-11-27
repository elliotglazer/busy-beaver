"""Price just guarded and clear-only binary sources with diagonal N2-right."""
from pathlib import Path
from itertools import product
import hashlib
import json
import time
import binary_formula_n as b
import q_pa_cleanup as cleanup
from binary_parser_core import clear
import word_dp

HERE=Path(__file__).resolve().parent
q=b.q
OLD_AXIOMS=b.axioms
diagonal=q.E(q.A(q.A('a','b'),'b'),q.A('a','b'))
axioms=[(name,diagonal if name=='N2_right' else f) for name,f in OLD_AXIOMS]
assert sum(f!=g for (_,f),(_,g) in zip(axioms,OLD_AXIOMS))==1
tokens=[t for _,f in axioms for t in q.old.q.tokens(f)]
emitter=q.old.q.balance([b.mac[t] for t in tokens])
edits={**b.edits,(503,3658):emitter}


def configure():
    # Parameterize the existing helpers only in this Python process.
    # No accepted source, generator or table is edited.
    b.axioms=axioms
    b.tokens=tokens
    b.emitter=emitter
    b.edits=edits


def remove_guard(tree):
    before=q.s.sites(tree)
    start,end=b.mapped(3658),b.mapped(3692)
    assert before[end][1:]==('CB',1) or before[end][1:]==['CB',1]
    replacement=((clear(3),clear(4)),clear(5))
    after=cleanup.replace_guard(tree,start,end,replacement)
    rows=q.s.sites(after)
    old_cfg,new_cfg=q.s.graph_intervals(before),q.s.graph_intervals(rows)
    assert new_cfg==q.s.graph_arithmetic(rows)[0]
    delta=q.sp.size(replacement)-(end-start)
    def remap(i):
        if i<=start:return i
        assert i>=end
        return i+delta
    count=0
    for i in list(range(start))+list(range(end,len(before))):
        j=remap(i)
        assert rows[j][1:]==before[i][1:]
        assert new_cfg[j]==[old_cfg[i][0],[remap(k) for k in old_cfg[i][1]]]
        count+=1
    return after,{'span':[start,end],'replacement_leaves':q.sp.size(replacement),
                  'unchanged_outside_instructions':count,'delta':delta}


def main():
    base=HERE/'binary-formula-n.sites.json'
    base_hash=hashlib.sha256(base.read_bytes()).hexdigest()
    assert base_hash=='d0932824189b8687463049cf2455f62e3732d947848b8d6b405355544091ec0c'
    configure()
    old_right=dict(OLD_AXIOMS)['N2_right']
    for a,c in product(range(7),repeat=2):
        env={'a':a,'b':c,'c':c}
        ante=2*b.p.pair(c,c)+3
        consequent=b.encode(diagonal,env)
        assert b.encode(old_right,env)==2*b.p.pair(ante,consequent)
    word_dp.e.mac=b.mac
    source=q.sp.apply_closed_splices(q.pa.tree,edits)
    started=time.monotonic()
    guarded=word_dp.optimize(source,b.mapped(503),b.mapped(503)+q.sp.size(emitter),tokens,width=1,zero_bound=6)
    assert [r[1:] for r in q.s.sites(guarded)]==[r[1:] for r in q.s.sites(source)]
    assert q.s.graph_intervals(q.s.sites(guarded))==q.s.graph_intervals(q.s.sites(source))
    contract=b.composition(q.s.sites(guarded))
    assert b.word_checks()==19
    unguarded,cleanup_contract=remove_guard(guarded)
    prior_gate=b.gate
    b.gate=lambda c,D,H:b.n1(D)
    assert b.word_checks()==19
    b.gate=prior_gate
    variants=[]
    for name,tree in [('guarded',guarded),('unguarded',unguarded)]:
        raw=q.s.compact(q.s.sites(tree))
        path=HERE/f'diagonal-binary-{name}.sites.json'
        path.write_bytes(raw)
        variants.append({'name':name,'source':str(path),'source_sha256':hashlib.sha256(raw).hexdigest(),
                         'metrics':q.s.metrics(tree)})
    best=min(variants,key=lambda r:tuple(r['metrics'][k] for k in ('dag_nodes','maximum_depth','leaf_occurrences')))
    report={'status':'DIAGONAL_BINARY_TWO_SOURCES_PASS','axioms':axioms,
            'base_source_sha256':base_hash,'old_to_diagonal_numeric_instances':49,
            'guarded_contract':contract,'clear_only_contract':cleanup_contract,
            'symbolic_command_identities_per_variant':19,'variants':variants,'best':best,
            'seconds':time.monotonic()-started,'allocation_attempts':0,
            'scope':'One theory-row change; same headcount. Conventional quotient calibration reviewed separately.'}
    (HERE/'diagonal-binary-source.json').write_text(json.dumps(report,indent=2)+'\n')
    assert hashlib.sha256(base.read_bytes()).hexdigest()==base_hash
    print(json.dumps({k:report[k] for k in ('status','variants','best','seconds')}))


if __name__=='__main__':main()
