"""Twelve equivalent codings of Q203's single common-origin row."""
from pathlib import Path
from itertools import permutations
import hashlib
import json
import time
import no_right_n as n
import word_dp

HERE=Path(__file__).resolve().parent
q,p=n.q,n.p


def row(orientation,perm):
    a,b,c=perm
    if orientation=='incoming':return q.I(q.E(c,a),q.I(q.E(c,b),q.E(a,b)))
    assert orientation=='outgoing'
    return q.I(q.E(a,c),q.I(q.E(b,c),q.E(a,b)))


def setup(orientation,perm):
    axioms=[(name,row(orientation,perm) if name=='common_origin' else f) for name,f in n.axioms]
    tokens=[t for _,f in axioms for t in q.old.q.tokens(f)]
    emitter=q.old.q.balance([n.mac[t] for t in tokens])
    return axioms,tokens,emitter


def proof_checks():
    results={}
    for given in ('incoming','outgoing'):
        facts=[('a','c'),('b','c'),('a','a'),('b','b')] if given=='incoming' else [('c','a'),('c','b'),('a','a'),('b','b')]
        steps=[(0,2,'c','a','a'),(1,3,'c','b','b'),(4,5,'a','b','c')] if given=='incoming' else [(2,0,'a','c','a'),(3,1,'b','c','b'),(4,5,'a','b','c')]
        for i,j,a,b,c in steps:
            assert 0<=i<len(facts) and 0<=j<len(facts)
            expected=((c,a),(c,b)) if given=='incoming' else ((a,c),(b,c))
            assert (facts[i],facts[j])==expected
            facts.append((a,b))
        assert facts[-1]==('a','b')
        results[given]={'premises':facts[:2],'reflexivity_instances':facts[2:4],
                        'rule_instances':3,'MP_steps_after_instantiation':6,
                        'derived_equalities':facts[4:]}
    return results


def composition(source,orientation,perm):
    axioms,tokens,emitter=setup(orientation,perm)
    rows=json.loads(source.read_text())
    explicit=q.sp.apply_closed_splices(q.pa.tree,{(503,3658):emitter})
    explicit=q.sp.apply_closed_splices(explicit,{(50,131):q.mac['2']})
    assert [r[1:] for r in rows]==[r[1:] for r in q.s.sites(explicit)]
    assert q.s.graph_intervals(rows)==q.s.graph_intervals(q.s.sites(explicit))
    assert q.s.graph_intervals(rows)==q.s.graph_arithmetic(rows)[0]
    D,H,c=p.add('old_d','x'),p.add('old_h','y'),'selector'
    rho=p.C(4,0,p.C(4,0,p.C(4,0,H,'old_d'),D),p.C(4,0,p.C(4,0,D,H),p.C(4,0,c,H)))
    top,stack=rho,['old_top',2]
    env={'a':D,'b':H,'c':c}
    for token in tokens:
        if token in env:stack.append(top);top=env[token]
        elif token.isdigit():stack.append(top);top=int(token)
        else:top=p.C(1 if token=='A' else 4,1 if token=='A' else 3 if token=='E' else 0,stack.pop(),top)
    assert top==n.encode(n.g.guarded,env)
    assert stack==['old_top',2,rho]+[n.encode(f,env) for _,f in axioms[:-1]]
    assert len(stack)-1==8
    return {'uniform_rows':7,'heads_before_saved_top':8,'reflexivity_output':3,
            'relative_false':7,'bridge_instance':148,'machine_goal':1,
            'complete_N1_selector':'DISCARD; AX(x+1,x,0); POP^9',
            'common_origin_orientation':orientation,'common_origin_parameter_order':list(perm),
            'all_unaffected_word_and_CFG_edges_preserved':True}


def main():
    old=HERE/'no-right-n.sites.json'
    old_hash=hashlib.sha256(old.read_bytes()).hexdigest()
    assert old_hash=='afda58bc6dc7c47b469acf7ad4bae90ae7ea27b22fbfef91df83abfbbd99c5b8'
    old_metrics=q.s.metrics(q.s.tree(json.loads(old.read_text())))
    assert n.word_checks()==18
    proofs=proof_checks()
    word_dp.e.mac=n.mac
    results=[]
    best=None
    started=time.monotonic()
    for orientation in ('incoming','outgoing'):
        for perm in permutations('abc'):
            axioms,tokens,emitter=setup(orientation,perm)
            source=q.sp.apply_closed_splices(q.pa.tree,{(503,3658):emitter})
            opt=word_dp.optimize(source,503,503+q.sp.size(emitter),tokens,width=1,zero_bound=6)
            final=q.sp.apply_closed_splices(opt,{(50,131):q.mac['2']})
            rows=q.s.sites(final)
            explicit=q.sp.apply_closed_splices(source,{(50,131):q.mac['2']})
            assert [r[1:] for r in rows]==[r[1:] for r in q.s.sites(explicit)]
            assert q.s.graph_intervals(rows)==q.s.graph_intervals(q.s.sites(explicit))
            metrics=q.s.metrics(final)
            raw=q.s.compact(rows)
            record={'orientation':orientation,'permutation':list(perm),
                    'metrics':metrics,'source_sha256':hashlib.sha256(raw).hexdigest()}
            results.append(record)
            key=tuple(metrics[k] for k in ('dag_nodes','maximum_depth','leaf_occurrences'))
            if best is None or key<best[0]:best=(key,record,raw,axioms)
    assert hashlib.sha256(old.read_bytes()).hexdigest()==old_hash
    assert len(results)==12
    report={'status':'TWELVE_EQUIVALENT_ROWS_PRICED','old_source_sha256':old_hash,
            'old_metrics':old_metrics,'uniform_derivations':proofs,'variants':results,
            'best':best[1],'seconds':time.monotonic()-started,
            'allocation_attempts':0}
    if best[1]['metrics']['dag_nodes']<old_metrics['dag_nodes']:
        target=HERE/'common-origin-best.sites.json'
        target.write_bytes(best[2])
        config={**best[1],'axioms':best[3]}
        (HERE/'common-origin-best-config.json').write_text(json.dumps(config,indent=2)+'\n')
        report['best_contract']=composition(target,best[1]['orientation'],best[1]['permutation'])
    (HERE/'common-origin-price.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'status':report['status'],'old_metrics':old_metrics,'variants':results,'best':best[1],'seconds':report['seconds']}))


if __name__=='__main__':main()
