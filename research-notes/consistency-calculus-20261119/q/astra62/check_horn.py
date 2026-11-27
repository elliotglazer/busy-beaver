import json
from horn_translate import *
from check_spines import build

def ui(a,x,t0,b):
    pieces=q.tokens(t0)
    return (4,q.Imp(q.All(x,a),b),[len(pieces),*pieces])
def test():
    samples=[[(7,f,[i])] for i,f in enumerate(q.EQ_AXIOMS)]
    samples.extend([[(8,f,[i])] for i,f in enumerate(q.Q_AXIOMS)])
    samples.extend([build(3,w) for w in ((0,1,0),(1,0,1))])
    for tag in (q.Add,q.Mul):
        for x in (0,1,2,3,7,18,129,2**130+3):
            y=x+3
            v=q.Succ(q.Var(y+1))
            a=q.All(y,q.Imp(q.F,q.Eq(tag(q.Var(x),q.Z),q.Var(y))))
            b=q.All(y,q.Imp(q.F,q.Eq(tag(v,q.Z),q.Var(y))))
            samples.append([ui(a,x,v,b)])
            samples.append([ui(q.All(x,a),x,q.Var(y),q.All(x,a))])
            samples.append([(6,q.Imp(q.All(x,a),q.All(x,q.All(x,a))),[])])
    for x,y in [(0,2),(2,0),(1,3),(2,4),(3,5),(4,6)]:
        f=q.Eq(q.Var(y),q.Z)
        samples.append([(6,q.Imp(f,q.All(x,f)),[])])
    f=q.Eq(q.Mul(q.Var(3),q.Z),q.Z)
    samples.append([(6,q.Imp(f,q.All(2,f)),[])])
    f=q.Eq(q.Succ(q.Var(0)),q.Var(0))
    g=q.Eq(q.Succ(q.Z),q.Z)
    samples.append([ui(f,0,q.Z,g)])
    a,b,c=q.Q_AXIOMS[:3]
    samples += [[row] for row in [
        (1,q.Imp(q.Imp(a,q.Imp(b,c)),q.Imp(q.Imp(a,b),q.Imp(a,c))),[]),
        (2,q.Imp(q.Imp(q.Imp(a,b),a),a),[]),
        (3,q.Imp(q.F,a),[]),
        (5,q.Imp(q.All(0,q.Imp(a,b)),q.Imp(q.All(0,a),q.All(0,b))),[])]]
    total=0;covered=set()
    for source in samples:
        cert=compile_rows(source)
        assert check(cert,False) and not check(cert)
        actual=extract(cert)
        assert actual==source
        q.check_fields(q.proof_fields(actual),require_refutation=False)
        total+=len(cert);covered.update(RULES[r][0] for r,_,_ in cert)
    # Apply K to raw junk in formula sort; extraction still emits ordinary K.
    junk=O
    J=Th(I(junk,I(Z,junk)))
    c=[(BY_NAME['K'],J,[])]
    assert check(c,False) and not check(c)
    q.check_fields(q.proof_fields(extract(c)),require_refutation=False)
    # A malformed equality witness for labels cannot justify a false substitution.
    assert not check([(BY_NAME['neq-OL'],Ne(O,O),[])],False)
    assert not check([(BY_NAME['MP'],Th(F),[0,0])],False)
    print(json.dumps(dict(prefixes=len(samples),horn_rows=total,clause_ids_hit=len(covered),unhit=sorted(set(r[0] for r in RULES)-covered),round_trips_exact=True)))
if __name__=='__main__':test()

