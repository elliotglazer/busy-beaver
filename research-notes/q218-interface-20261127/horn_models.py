"""Recover concrete finite countermodels from the FINAL Horn-backdoor unit-GEN fixed point."""
from itertools import product
from horn_backdoor import initial,cover,branch


def model(seeds,paid,bk,deny=None):
    prefix = [] if deny is None else [-deny]
    for values in product((False,True),repeat=len(bk)):
        literals = prefix+[j if b else -j for j,b in zip(bk,values)]
        v,_,_ = branch(seeds,paid,literals)
        if v is not None:
            return v
    return None


def stationary(d,visible,cap):
    out,seeds,paid,gens = initial(d,visible)
    clauses = set(seeds)
    bk = cover(seeds)
    if len(bk) > cap:
        raise ValueError("phase backdoor exceeded")
    while True:
        before = len(clauses)
        if model(clauses,paid,bk) is None:
            return None
        for a,x,q in gens:
            if (q,) not in clauses and model(clauses,paid,bk,a) is None:
                clauses.add((q,))
        if len(clauses) == before:
            break
    result = {None:model(clauses,paid,bk)}
    for a,x,q in gens:
        if (q,) not in clauses and a not in result:
            result[a] = model(clauses,paid,bk,a)
    for denied,v in result.items():
        if v is None or (denied is not None and v[denied]):
            raise AssertionError("missing final countermodel")
        if not all(any(v[abs(l)] == (l>0) for l in cl) for cl in clauses):
            raise AssertionError("countermodel does not satisfy the entire final bank")
    return result,clauses,bk
