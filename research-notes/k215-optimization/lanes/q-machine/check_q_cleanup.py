"""Exact cleanup entry/exit calculation and unchanged command contracts."""
from pathlib import Path
import json
import hashlib
import q_pa_driver as q
import check_q_pa_words as w

HERE = Path(__file__).resolve().parent


def main():
    path = HERE/'q-pa-cleanup.sites.json'
    rows = json.loads(path.read_text())
    cfg = q.s.graph_intervals(rows)
    assert cfg == q.s.graph_arithmetic(rows)[0]
    start = 3197
    exit_at = 3799+len(rows)-len(q.pa.rows)
    cases = 0
    for a in range(6):
        for d in range(6):
            for h in range(6):
                for top in (0,1,548):
                    r = [17,top,21,a,d,h,0,0,19]
                    at = start
                    for tick in range(100):
                        if at == exit_at:break
                        (op,*args),dest = cfg[at]
                        if op == 'decrement':
                            if r[args[0]]:r[args[0]]-=1;at=dest[1]
                            else:at=dest[0]
                        else:
                            assert op == 'identity'
                            at = dest[0]
                    else:raise AssertionError('Cleanup execution bound')
                    assert r == [17,top,21,0,0,0,0,0,19]
                    assert tick == 2*(a+d+h)+4
                    cases += 1

    old_heads = w.heads
    w.heads = lambda D,H,c,d,h:old_heads(D,H,c,d,h)[:-1]+[2]
    w.gate = lambda c,D,H:548
    t,stack,d,h,a,D,H,c,b = [w.var(n) for n in ('t','stack','d','h','a','D','H','c','b')]
    assert w.run(w.POP,(t,w.cons(a,stack),d,h)) == (t,stack,0,a)
    assert w.run(w.PUSH,(t,stack,d,h)) == (0,w.cons(t,stack),0,0)
    assert w.run(w.DISCARD,(t,stack,0,0)) == (0,stack,0,0)
    identities = 3
    for j in range(1,10):
        word = w.DISCARD+[w.AX(c,D,H)]+[w.SHIFT]*(j+1)+w.pops(w.M-j)
        assert w.run(word,(t,stack,0,0)) == (w.heads(D,H,c,0,0)[j-1],stack,0,0)
        identities += 1
    assert w.run(w.DISCARD+[w.AX(0,0,0)]+w.pops(w.M+1),(t,stack,0,0)) == (548,stack,0,0)
    identities += 1
    for u in (0,w.var('positive_u',positive=True)):
        x = w.var('x')
        word = w.DISCARD+([] if u == 0 else [w.MP(u)])+[w.AX(b,x,c)]+[w.SHIFT]*w.M+w.POP
        assert w.run(word,(t,stack,0,0)) == (w.Code('rho',(w.add(u,x),b,c,u)),stack,0,0)
        identities += 1
    for antecedent in (0,1,w.var('a>=2',positive=True)):
        word = [w.SHIFT,w.SHIFT,w.MP(b),w.AX(b,0,0)]+[w.SHIFT]*(w.M+2)
        state = (0,w.cons(antecedent,w.cons(w.I(antecedent,b),stack)),0,0)
        assert w.run(word,state) == (None if antecedent == 1 else (b,stack,0,0))
        identities += 1
    report = {'status':'PASS_UNGUARDED_BRIDGE_CLEANUP','cleanup_cases':cases,
              'entry_ordinal':start,'exit_ordinal':exit_at,
              'exact_cleanup_source_steps':'2*(selector+D+H)+4',
              'input_scratch_requirement':'register6=register7=0, supplied by AX macros',
              'preserved_registers':[0,1,2,6,7,8],'cleared_registers':[3,4,5],
              'symbolic_command_identities':identities,'AX_top':548,
              'source_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
              'scope':'Exact finite instruction bindings and symbolic command identities; '
                      'uniform cleanup proof is the standard decrement-loop induction, not a new kernel theorem.'}
    (HERE/'q-pa-cleanup-check.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':main()
