"""Complete all nonpropositional original-Q heads from frozen principal universals and a shallow stock."""
from minor_completion import frozen_types,put_tree,substituted
from theorem_bank import validate_dictionary
from horn import num,obj,q


def principal_heads(d,shells,M):
    validate_dictionary(d)
    if type(M) is not int or M < 0:
        raise ValueError("invalid label stock limit")
    frozen = list(d.nodes)
    sorts,_ = frozen_types(frozen)
    wanted = sorted(set(shells))
    if any(type(j) is not int or not 0 <= j < len(frozen) or sorts[j] != "f" or frozen[j][0] != "Q"
           for j in wanted):
        raise ValueError("invalid principal universal")
    z = d.intern(("Z",))
    vs = [d.intern(("V",put_tree(d,num(i)))) for i in range(M)]
    stock = set([z,*vs])
    stock.update(d.intern(("S",v)) for v in vs)
    for op in ("A","M"):
        stock.update(d.intern((op,v,w)) for v in vs for w in vs)
    sorts,free = frozen_types(d.nodes)
    by_label = {}
    direct = set()
    gen = set()
    for source in wanted:
        _,x,a = frozen[source]
        by_label.setdefault(x,[]).append((source,a))
        gen.add((a,source))
        direct.add(d.intern(("I",a,source)))                    # V; NF checked by original chart
        if frozen[a][0] == "I":
            _,b,c = frozen[a]
            left = d.intern(("Q",x,b))
            right = d.intern(("Q",x,c))
            direct.add(d.intern(("I",source,d.intern(("I",left,right)))))  # QK
    for x,group in by_label.items():
        for t in sorted(stock):
            translated = substituted(d,frozen,sorts,free,x,t)
            for source,a in group:
                if translated[a] is not None:
                    direct.add(d.intern(("I",source,translated[a])))       # UI, SF checked
    direct.update(put_tree(d,obj(head)) for head in q.EQ_AXIOMS+q.Q_AXIOMS)
    return direct,gen,stock
