"""Finite models for the stationary paid-gate GEN argument. All assignments cover paid variables only."""
from elimination_phase import min_degree, project, setup, width


def satisfies(clause,assignment):
    return any(assignment[abs(lit)] == (lit>0) for lit in clause)


def one_model(clauses,order,reject=None):
    initial = set(clauses)
    if reject is not None:
        initial.add((-reject,))
    active,stack = set(initial),[]
    if () in active:
        return None
    for j in order:
        positive,negative,rest = [],[],set()
        for cl in active:
            if j in cl:
                positive.append(tuple(l for l in cl if l != j))
            elif -j in cl:
                negative.append(tuple(l for l in cl if l != -j))
            else:
                rest.add(cl)
        stack.append((j,positive,negative))
        for a in positive:
            for b in negative:
                s = set(a)|set(b)
                if not s:
                    return None
                if not any(-l in s for l in s):
                    rest.add(tuple(sorted(s)))
        active = rest
    if active:
        raise ValueError("incomplete variable order")
    assignment = {}
    for j,pos,neg in reversed(stack):
        must_true = any(not satisfies(c,assignment) for c in pos)
        must_false = any(not satisfies(c,assignment) for c in neg)
        if must_true and must_false:
            raise AssertionError("resolvent failed")
        assignment[j] = must_true
    if not all(satisfies(cl,assignment) for cl in initial):
        raise AssertionError("reconstructed assignment fails a clause")
    return assignment


def family(d,cap,visible=None,order=None):
    chart,db,paid,generalizations = setup(d,visible)
    seeds = dict(db.index)
    order = min_degree(paid,seeds) if order is None else order
    if width(paid,seeds,order) > cap:
        raise ValueError("phase width exceeded")
    while True:
        before = len(seeds)
        if project(db,seeds,order)[0] is not None:
            return None
        for body,binder,head in generalizations:
            if (head,) in seeds:
                continue
            empty,unit,_ = project(db,seeds,order,body)
            if empty is not None:
                return None
            if unit is not None:
                seeds[(head,)] = db.add((head,),"gen",(unit,),(binder,head-1))
        if len(seeds) == before:
            break
    models = {None:one_model(seeds,order)}
    for body,_,head in generalizations:
        if (head,) not in seeds and body not in models:
            models[body] = one_model(seeds,order,reject=body)
    if any(v is None for v in models.values()):
        raise AssertionError("stationary-family reconstruction failed")
    return models,seeds
