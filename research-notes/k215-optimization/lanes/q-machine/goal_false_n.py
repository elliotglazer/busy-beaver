"""Replace relative false7 by goal1 in the single N2-forward row."""
from pathlib import Path
from itertools import product
import hashlib
import json
import time
import no_right_n as n
import word_dp

HERE=Path(__file__).resolve().parent
q,p=n.q,n.p
old_forward=n.axioms[0][1]
assert n.axioms[0][0]=='N2_forward'
assert old_forward[0]=='I' and old_forward[2][0]=='I'
assert old_forward[2][1][0]=='I'
assert old_forward[2][1][2]==n.g.a.F
new_forward=q.I(old_forward[1],q.I(q.I(old_forward[2][1][1],'1'),old_forward[2][2]))
axioms=[(name,new_forward if name=='N2_forward' else f) for name,f in n.axioms]
assert sum(f!=g for (_,f),(_,g) in zip(axioms,n.axioms))==1
tokens=[t for _,f in axioms for t in q.old.q.tokens(f)]
emitter=q.old.q.balance([n.mac[t] for t in tokens])


def adapter_checks():
    def imp(a,b):return not a or b
    cases=0
    for F,G,L,P,R in product((False,True),repeat=5):
        old=imp(L,imp(imp(P,F),R))
        new=imp(L,imp(imp(P,G),R))
        assert imp(imp(F,G),imp(new,old))
        assert imp(imp(G,F),imp(old,new))
        cases+=1
    for F,G in product((False,True),repeat=2):
        assert imp(imp(imp(G,F),G),G)
    # The old-to-new direction does not follow from F->G alone.
    F,G,L,P,R=False,True,True,True,False
    old=imp(L,imp(imp(P,F),R))
    new=imp(L,imp(imp(P,G),R))
    assert imp(F,G) and old and not new
    return {'two_adapter_tautologies_assignments':cases,'Peirce_assignments':4,
            'direction':'F->G gives new->old; G->F gives old->new',
            'rejected_direction_countervaluation':{'F':F,'G':G,'L':L,'P':P,'R':R}}


def composition(source):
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
            'N2_forward_false':1,'N1_zero_antecedent':7,'bridge_instance':148,'machine_goal':1,
            'complete_N1_selector':'DISCARD; AX(x+1,x,0); POP^9',
            'all_unaffected_word_and_CFG_edges_preserved':True}


def main():
    old=HERE/'no-right-n.sites.json'
    old_hash=hashlib.sha256(old.read_bytes()).hexdigest()
    assert old_hash=='afda58bc6dc7c47b469acf7ad4bae90ae7ea27b22fbfef91df83abfbbd99c5b8'
    adapters=adapter_checks()
    assert n.word_checks()==18
    word_dp.e.mac=n.mac
    source=q.sp.apply_closed_splices(q.pa.tree,{(503,3658):emitter})
    started=time.monotonic()
    opt=word_dp.optimize(source,503,503+q.sp.size(emitter),tokens,width=1,zero_bound=6)
    final=q.sp.apply_closed_splices(opt,{(50,131):q.mac['2']})
    raw=q.s.compact(q.s.sites(final))
    target=HERE/'goal-false-n.sites.json'
    target.write_bytes(raw)
    contract=composition(target)
    assert hashlib.sha256(old.read_bytes()).hexdigest()==old_hash
    report={'status':'GOAL_FALSE_N_SOURCE_PASS','source_sha256':hashlib.sha256(raw).hexdigest(),
            'old_metrics':q.s.metrics(q.s.tree(json.loads(old.read_text()))),
            'new_metrics':q.s.metrics(final),'axioms':axioms,'contract':contract,
            'adapter_checks':adapters,'symbolic_command_identities':18,
            'optimization_seconds':time.monotonic()-started,
            'scope':'One exact N2-forward rewrite; finite refutation adapter, no literal table yet.'}
    (HERE/'goal-false-n-source.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ('axioms','contract')}))


if __name__=='__main__':main()
