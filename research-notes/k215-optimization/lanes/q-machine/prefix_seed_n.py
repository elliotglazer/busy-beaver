"""Use the initial truth slot for seed3 and remove its later emitted copy."""
from pathlib import Path
import hashlib
import json
import time
import goal_false_n as old
import word_dp

HERE=Path(__file__).resolve().parent
n=old.n
q,p,g,w=n.q,n.p,n.g,n.w
axioms=[(name,f) for name,f in old.axioms if name!='reflexivity_seed']
assert len(axioms)==6 and len(old.axioms)==7
tokens=[t for _,f in axioms for t in q.old.q.tokens(f)]
emitter=q.old.q.balance([n.mac[t] for t in tokens])


def word_checks():
    w.M=7
    w.heads=lambda D,H,c,d,h:[w.Code('head',(j,D,H,c)) for j in range(5,0,-1)]+[w.Code('rho',(D,c,H,d)),3]
    w.gate=n.gate
    w.POP=[w.AX(0,0,0)]+[w.SHIFT]*9
    w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*7+[w.MP(0)]
    w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*8+[w.MP(0)]
    t,stack,old_d,h,b,D,H,c,z=[w.var(k) for k in ('t','stack','old_d','h','b','D','H','c','z')]
    assert w.run(w.POP,(t,w.cons(z,stack),old_d,h))==(t,stack,0,z)
    assert w.run(w.PUSH,(t,stack,old_d,h))==(0,w.cons(t,stack),0,0)
    assert w.run(w.DISCARD,(t,stack,0,0))==(0,stack,0,0)
    checks=3
    for j in range(1,6):
        word=w.DISCARD+[w.AX(c,D,H)]+[w.SHIFT]*(j+1)+w.pops(7-j)
        assert w.run(word,(t,stack,0,0))==(w.heads(D,H,c,0,0)[j-1],stack,0,0)
        checks+=1
    seed_word=w.DISCARD+[w.AX(0,0,0)]+[w.SHIFT]*8
    assert w.run(seed_word,(t,stack,0,0))==(3,stack,0,0)
    checks+=1
    for x in (0,1,17,w.var('arbitrary_x')):
        word=w.DISCARD+[w.AX(g.successor(x),x,0)]+w.pops(8)
        assert w.run(word,(t,stack,0,0))==(n.n1(x),stack,0,0)
        checks+=1
    assert n.n1(0)==148
    for u in (0,1,w.var('u',positive=True)):
        x=w.var('offset')
        word=w.DISCARD+([] if u==0 else [w.MP(u)])+[w.AX(b,x,c)]+[w.SHIFT]*7+w.POP
        assert w.run(word,(t,stack,0,0))==(w.Code('rho',(w.add(u,x),b,c,u)),stack,0,0)
        checks+=1
    for ant in (0,1,w.var('positive_antecedent',positive=True)):
        word=[w.SHIFT,w.SHIFT,w.MP(b),w.AX(b,0,0)]+[w.SHIFT]*9
        assert w.run(word,(0,w.cons(ant,w.cons(w.I(ant,b),stack)),0,0))==(None if ant==1 else (b,stack,0,0))
        checks+=1
    return checks


def composition(source):
    rows=json.loads(source.read_text())
    explicit=q.sp.apply_closed_splices(q.pa.tree,{(503,3658):emitter})
    explicit=q.sp.apply_closed_splices(explicit,{(50,131):q.mac['3']})
    assert [r[1:] for r in rows]==[r[1:] for r in q.s.sites(explicit)]
    assert q.s.graph_intervals(rows)==q.s.graph_intervals(q.s.sites(explicit))
    assert q.s.graph_intervals(rows)==q.s.graph_arithmetic(rows)[0]
    top,stack=3,['old_top']
    regs={'a':'selector','d':'old_d','h':'old_h'}
    ops=['readH','push','copyH','push','copyD','cons','readD',
         'push','copyD','cons','push','copyD','push','copyH','cons',
         'push','copyA','push','copyH','cons','cons','cons']
    def push(v):
        nonlocal top
        stack.append(top)
        top=v
    for op in ops:
        if op=='push':push(0)
        elif op.startswith('copy'):top=p.add(top,regs[{'copyA':'a','copyD':'d','copyH':'h'}[op]])
        elif op=='cons':top=p.C(4,0,stack.pop(),top)
        elif op=='readH':regs['h']=p.add(regs['h'],'y')
        elif op=='readD':regs['d']=p.add(regs['d'],'x')
        else:raise AssertionError(op)
    D,H,c=regs['d'],regs['h'],regs['a']
    rho=p.C(4,0,p.C(4,0,p.C(4,0,H,'old_d'),D),p.C(4,0,p.C(4,0,D,H),p.C(4,0,c,H)))
    assert top==rho and stack==['old_top',3]
    env={'a':D,'b':H,'c':c}
    for token in tokens:
        if token in env:push(env[token])
        elif token.isdigit():push(int(token))
        else:top=p.C(1 if token=='A' else 4,1 if token=='A' else 3 if token=='E' else 0,stack.pop(),top)
    assert top==n.encode(g.guarded,env)
    assert stack==['old_top',3,rho]+[n.encode(f,env) for _,f in axioms[:-1]]
    assert len(stack)-1==7
    return {'uniform_rows':6,'heads_before_saved_top':7,'initial_slot_seed':3,
            'prefix_operations':len(ops),'N2_forward_false':1,'N1_zero_antecedent':7,
            'N1_zero_instance':148,'machine_goal':1,
            'seed_selector':'DISCARD; AX(0,0,0); Shift^8',
            'complete_N1_selector':'DISCARD; AX(x+1,x,0); POP^8',
            'all_unaffected_word_and_CFG_edges_preserved':True}


def remove_truth_atom(f):
    if f==2:return 0
    if f==0 or f%4!=0:return f
    a,b=p.unpair(f//4)
    assert a<f and b<f
    return n.d.imp(remove_truth_atom(a),remove_truth_atom(b))


def main():
    prior=HERE/'goal-false-n.sites.json'
    old_hash=hashlib.sha256(prior.read_bytes()).hexdigest()
    assert old_hash=='bd4afc90af7cc9f34f50bff29f210068de9cbe57ff546c4d501014cb5b597721'
    words=word_checks()
    p.q.mac=n.mac
    seed,steps=p.macro(['3'],{'a':5,'b':7,'c':11})
    assert seed==3
    for a in range(4):
        for b in range(4):
            for c in range(4):
                for _,f in old.axioms:
                    code=n.encode(f,dict(zip('abc',(a,b,c))))
                    assert remove_truth_atom(code)==code
    assert remove_truth_atom(2)==0 and remove_truth_atom(3)==3 and remove_truth_atom(1)==1
    word_dp.e.mac=n.mac
    source=q.sp.apply_closed_splices(q.pa.tree,{(503,3658):emitter})
    started=time.monotonic()
    opt=word_dp.optimize(source,503,503+q.sp.size(emitter),tokens,width=1,zero_bound=6)
    final=q.sp.apply_closed_splices(opt,{(50,131):q.mac['3']})
    raw=q.s.compact(q.s.sites(final))
    target=HERE/'prefix-seed-n.sites.json'
    target.write_bytes(raw)
    contract=composition(target)
    assert hashlib.sha256(prior.read_bytes()).hexdigest()==old_hash
    report={'status':'PREFIX_SEED_N_SOURCE_PASS','source_sha256':hashlib.sha256(raw).hexdigest(),
            'old_metrics':q.s.metrics(q.s.tree(json.loads(prior.read_text()))),
            'new_metrics':q.s.metrics(final),'axioms':axioms,'contract':contract,
            'symbolic_command_identities':words,'constant3_macro_steps':steps,
            'nonlogical_truth_substitution_cases':448,'optimization_seconds':time.monotonic()-started,
            'scope':'Initial truth slot now carries actual seed3; no literal table yet.'}
    (HERE/'prefix-seed-n-source.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ('axioms','contract')}))


if __name__=='__main__':main()
