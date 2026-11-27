"""Davis-Putnam projection with a checked paid-gate order and original unit GEN."""
from itertools import chain
from clause_saturation import canonical
from minor_completion import frozen_types
from seeded_bank import compute_seed


class ProofClauses:
    def __init__(self):
        self.rows,self.index = [],{}

    def add(self,cl,rule,refs=(),params=()):
        if cl not in self.index:
            self.index[cl] = len(self.rows)
            self.rows.append((cl,rule,refs,params))
        return self.index[cl]


def setup(d,visible=None):
    chart,seed = compute_seed(d)
    sorts,_ = frozen_types(d.nodes)
    paid = {j+1 for j,k in enumerate(sorts) if k == "f"}
    if visible is not None:
        requested = set(visible)
        if not requested <= paid:
            raise ValueError("invalid active formula identifier")
        paid = requested
    false = d.ids[("F",)]+1
    if false not in paid:
        raise ValueError("False must be active")
    db = ProofClauses()
    db.add((-false,),"false")
    gen = []
    for z in sorted(paid):
        j = z-1
        tag,*child = d.nodes[j]
        if tag == "I":
            a,b = [c+1 for c in child]
            if a not in paid or b not in paid:
                raise ValueError("unpaid Boolean child")
            for i,c in enumerate(((-z,-a,b),(z,a),(z,-b))):
                cl = canonical(c,3)
                if cl is not None:
                    db.add(cl,"definition",params=(j,i))
        elif tag == "Q" and child[1]+1 in paid:
            gen.append((child[1]+1,child[0],z))
        if j in seed:
            db.add((z,),"seed",params=(seed[j],))
    return chart,db,paid,gen


def graph(paid,clauses):
    adjacent = {j:set() for j in paid}
    for clause in clauses:
        vs = {abs(l) for l in clause}
        for j in vs:
            adjacent[j].update(vs-{j})
    return adjacent


def drop_vertex(adj,j):
    neighbors = adj.pop(j)
    for k in neighbors:
        adj[k].discard(j)
        adj[k].update(neighbors-{k})
    return len(neighbors)


def min_degree(paid,clauses):
    adj = graph(paid,clauses)
    order = []
    while adj:
        j = min(adj,key=lambda k:(len(adj[k]),k))
        order.append(j)
        drop_vertex(adj,j)
    return tuple(order)


def width(paid,clauses,order):
    if len(order) != len(paid) or set(order) != paid:
        raise ValueError("not a permutation of paid variables")
    adj,peak = graph(paid,clauses),0
    for j in order:
        peak = max(peak,drop_vertex(adj,j))
    return peak


def project(db,seeds,order,query=None):
    # Return the two independently usable original-Horn receipts (empty or +query).
    active = dict(seeds)
    peak = max((len(cl) for cl in active),default=0)
    for j in order:
        if j == query:
            continue
        pos,neg,remaining = [],[],{}
        for cl,row in active.items():
            if j in cl:
                pos.append((cl,row))
            elif -j in cl:
                neg.append((cl,row))
            else:
                remaining[cl] = row
        for p,pr in pos:
            for n,nr in neg:
                s = set(chain((l for l in p if l != j),(l for l in n if l != -j)))
                if any(-l in s for l in s):
                    continue
                cl = tuple(sorted(s))
                peak = max(peak,len(cl))
                if cl not in remaining:
                    remaining[cl] = db.add(cl,"resolution",(pr,nr),(j,))
                if not cl:
                    return remaining[cl],None,peak
        active = remaining
    if () in active:
        return active[()],None,peak
    if query is not None and (query,) in active and (-query,) in active:
        empty = db.add((),"resolution",(active[(query,)],active[(-query,)]),(query,))
        return empty,None,peak
    return None,active.get((query,)),peak


def eliminate(d,cap,goal=None,visible=None,order=None):
    chart,db,paid,gen = setup(d,visible)
    seeds = dict(db.index)
    if order is None:
        order = min_degree(paid,seeds)
    induced = width(paid,seeds,order)
    if induced > cap:
        return chart,db.rows,None,{"width":induced,"status":"width exceeded"}
    if goal is not None and goal+1 not in paid:
        raise ValueError("query not active")
    runs,largest = 0,0
    while True:
        before = len(seeds)
        def run(query):
            nonlocal runs,largest
            runs += 1
            empty,unit,peak = project(db,seeds,order,query)
            largest = max(peak,largest)
            return empty,unit
        empty,wanted = run(None if goal is None else goal+1)
        if empty is not None or wanted is not None:
            end = empty if empty is not None else wanted
            return chart,db.rows,end,{"width":induced,"runs":runs,"peak_clause":largest,"status":"proved"}
        for a,x,q in gen:
            if (q,) in seeds:
                continue
            empty,unit = run(a)
            if empty is not None:
                return chart,db.rows,empty,{"width":induced,"runs":runs,"peak_clause":largest,"status":"proved"}
            if unit is not None:
                seeds[(q,)] = db.add((q,),"gen",(unit,),(x,q-1))
        if len(seeds) == before:
            return chart,db.rows,None,{"width":induced,"runs":runs,"peak_clause":largest,"status":"saturated"}
