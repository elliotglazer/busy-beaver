"""Finite width-w clause saturation on paid formula DAG identifiers, with original GEN."""
from collections import defaultdict
from itertools import chain
from seeded_bank import compute_seed
from minor_completion import frozen_types


def canonical(literals,width):
    s = set(literals)
    if len(s) > width or any(-x in s for x in s):
        return None
    return tuple(sorted(s))


def saturate(d,width,goal=None):
    if width < 3:
        raise ValueError("gate clauses require width at least three")
    chart,seed = compute_seed(d)
    sorts,_ = frozen_types(d.nodes)
    rows,idx,uses,universals = [],{},defaultdict(list),defaultdict(list)
    def add(literals,rule,refs=(),params=()):
        cl = canonical(literals,width)
        if cl is not None and cl not in idx:
            i = len(rows)
            idx[cl] = i
            rows.append((cl,rule,refs,params))
            for lit in cl:
                uses[lit].append(i)
    false = d.ids[("F",)]
    add((-(false+1),),"false")
    for j,(tag,*ch) in enumerate(d.nodes):
        if sorts[j] != "f":
            continue
        z = j+1
        if tag == "I":
            a,b = (k+1 for k in ch)
            add((-z,-a,b),"definition",params=(j,0))
            add((z,a),"definition",params=(j,1))
            add((z,-b),"definition",params=(j,2))
        elif tag == "Q":
            x,a = ch
            universals[a+1].append((x,j))
        if j in seed:
            add((z,),"seed",params=(seed[j],))
    target = () if goal is None else (goal+1,)
    cursor = 0
    while cursor < len(rows) and target not in idx:
        cl = rows[cursor][0]
        if len(cl) == 1 and cl[0] > 0:
            for x,j in universals[cl[0]]:
                add((j+1,),"gen",(cursor,),(x,j))
        for lit in cl:
            for k in uses[-lit]:
                if k >= cursor:
                    break
                other = rows[k][0]
                a = (u for u in cl if u != lit)
                b = (u for u in other if u != -lit)
                refs = (cursor,k) if lit > 0 else (k,cursor)
                add(chain(a,b),"resolution",refs,(abs(lit),))
        cursor += 1
    return chart,rows,idx.get(target)
