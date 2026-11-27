"""Ordinary G, ground Horn and codec checks for the arbitrary local UI construction."""
from random import Random
from delta_codec import search_delta
from general_ui import LocalUI, target
from live_interface import replay
from object_chart_checks import find
from horn import obj, q

def sample(rng, depth, term=False):
    labels = (0,1,2,7,32, (1 << 70) + 17)
    if term:
        if depth == 0 or rng.randrange(4) == 0:
            return q.Z if rng.randrange(3) == 0 else q.Var(rng.choice(labels))
        tag = rng.randrange(3)
        one = sample(rng,depth-1,True)
        if tag == 0:
            return q.Succ(one)
        return (q.Add if tag == 1 else q.Mul)(one,sample(rng,depth-1,True))
    if depth == 0:
        return q.F if rng.randrange(4) == 0 else q.Eq(sample(rng,2,True),sample(rng,2,True))
    tag = rng.randrange(4)
    if tag == 0:
        return q.Imp(sample(rng,depth-1),sample(rng,depth-1))
    if tag == 1:
        return q.Eq(sample(rng,depth,True),sample(rng,depth,True))
    return (q.All if tag == 2 else q.Exists)(rng.choice(labels),sample(rng,depth-1))

def verify(a):
    w = LocalUI(a).build()
    d, cert, _ = replay(w.path)
    end = target(a)
    assert cert[-1][1] == ("Th",find(d,obj(end)))
    assert q.check_fields(q.proof_fields([(4,end,[1,1])]),require_refutation=False)["rows"] == 1
    return len(q.tokens(a)),len(cert),w.peak,w.delta_peak,w.max_facts

def main():
    rng = Random(3029)
    for _ in range(36):
        verify(sample(rng,3))
    base = q.Eq(q.Var(0),q.Succ(q.Z))
    print("36 arbitrary formulas including shadowing and large binary labels passed exact G and Horn replay")
    for depth in (1,3,5,7):
        a = base
        for _ in range(depth):
            a = q.Imp(a,a)
        print("balanced",depth,verify(a))
    blocked = q.All(0,q.Imp(base,q.All(7,base)))
    print("blocked",verify(blocked))
    no, visited = search_delta(10)
    assert no is None
    aux, _ = search_delta(20,lambda s:any(f[0] == "NF" for f in s[1]))
    assert aux is not None
    print(f"delta search exhausts {visited} states at 10 bits; auxiliary path has {len(aux)} actions")

if __name__ == "__main__":
    main()
