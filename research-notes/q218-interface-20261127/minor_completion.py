"""Polynomial axiom completion from the named minor premises of ordinary MP steps."""
from theorem_bank import Objects, validate_dictionary
from axiom_corpus import SIGNATURE
from object_chart import Closure
from horn import obj,q


def put_tree(d,tree):
    return d.intern((tree[0],*(put_tree(d,kid) for kid in tree[1:])))


def frozen_types(nodes):
    sorts,free = [],[]
    for tag,*children in nodes:
        sort,needs = SIGNATURE[tag]
        sort = sort if all(sorts[j] == k for j,k in zip(children,needs)) else None
        sorts.append(sort)
        if sort is None or sort == "l":
            free.append(frozenset())
        elif tag == "V":
            free.append(frozenset(children))
        elif tag == "Q":
            free.append(free[children[1]]-{children[0]})
        else:
            free.append(frozenset().union(*(free[c] for c in children)))
    return sorts,free


def substituted(d,nodes,sorts,free,x,t):
    out = []
    for j,(tag,*kids) in enumerate(nodes):
        if sorts[j] not in ("t","f") or x not in free[j]:
            result = j
        elif tag == "V":
            result = t
        elif tag == "Q":
            y,body = kids
            child = out[body]
            result = None if y in free[t] or child is None else d.intern(("Q",y,child))
        else:
            new = [out[k] for k in kids]
            result = None if None in new else d.intern((tag,*new))
        out.append(result)
    return out


def complete_minor_pool(d):
    validate_dictionary(d)
    d.intern(("Z",))
    nodes = list(d.nodes)
    sorts,free = frozen_types(nodes)
    formulas = [j for j,k in enumerate(sorts) if k == "f"]
    labels = [j for j,k in enumerate(sorts) if k == "l"]
    terms = [j for j,k in enumerate(sorts) if k == "t"]
    def imp(a,b):
        return d.intern(("I",a,b))
    def all_(x,a):
        return d.intern(("Q",x,a))
    for a in formulas:
        for b in formulas:
            imp(a,imp(b,a))                                      # K
        for x in labels:
            imp(a,all_(x,a))                                    # V, NF checked by chart
    universals = {}
    for left in formulas:
        node = nodes[left]
        if node[0] == "I":
            _,a,b = node
            if nodes[b][0] == "I":
                _,v,c = nodes[b]
                imp(left,imp(imp(a,v),imp(a,c)))                 # S
            if nodes[a][0] == "I" and nodes[a][1] == b:
                imp(left,b)                                     # Peirce
        elif node[0] == "Q":
            _,x,a = node
            universals.setdefault(x,[]).append((left,a))
            if nodes[a][0] == "I":
                _,b,c = nodes[a]
                imp(left,imp(all_(x,b),all_(x,c)))               # QK
    for x,heads in universals.items():
        for t in terms:
            dst = substituted(d,nodes,sorts,free,x,t)
            for src,a in heads:
                if dst[a] is not None:
                    imp(src,dst[a])                             # UI, SF checked by chart
    for ax in q.EQ_AXIOMS+q.Q_AXIOMS:
        put_tree(d,obj(ax))
    return d
