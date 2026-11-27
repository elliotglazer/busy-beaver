"""Automatic small Horn backdoor with original proof rows for every priced clause."""
from itertools import combinations,product
from clause_hilbert import Hilbert, R, clause_step
from elimination_phase import setup
from live_interface import Objects,check_proof


def canonical(literals):
    s = set(literals)
    return None if any(-l in s for l in s) else tuple(sorted(s))


def chain(d,paid,root):
    # Read only a right implication spine; every ordinary antecedent must be a paid literal.
    f = d.ids[("F",)]
    j,ants,lits = root,[],[]
    while j+1 not in paid and d.nodes[j][0] == "I":
        _,a,j = d.nodes[j]
        if a+1 in paid:
            lit = -(a+1)
        elif d.nodes[a][0] == "I" and d.nodes[a][2] == f and d.nodes[a][1]+1 in paid:
            lit = d.nodes[a][1]+1
        else:
            return None
        ants.append(a)
        lits.append(lit)
    if j != f:
        if j+1 not in paid:
            return None
        lits.append(j+1)
    cl = canonical(lits)
    return (cl,tuple(ants),j) if cl is not None else None


def initial(d,visible):
    chart,db,paid,gens = setup(d,visible)
    ground = Objects()
    for j,node in enumerate(d.nodes):
        assert ground.intern(node) == j
    out = Hilbert(ground,chart.rows)
    seeds = {}
    for cl,rule,refs,params in db.rows:
        if rule == "seed":
            continue
        r = clause_step(out,cl,rule,(),params,())
        seeds[cl] = r, tuple(out.complement(l) for l in cl), out.f
    for i,(_,fact,_) in enumerate(chart.rows):
        if fact[0] == "Th":
            plan = chain(d,paid,fact[1])
            if plan is not None:
                cl,ants,tail = plan
                seeds.setdefault(cl,(i,ants,tail))
    return out,seeds,paid,gens


def cover(clauses):
    # Endpoints of a maximal matching cover every co-positive pair.
    used = set()
    for cl in clauses:
        for a,b in combinations((l for l in cl if l > 0),2):
            if a not in used and b not in used:
                used.update((a,b))
    return tuple(sorted(used))


def branch(seeds,paid,initial_lits):
    val,hist = {},[]
    for l in initial_lits:
        x = abs(l)
        if x in val and val[x] != (l>0):
            return None,hist,("opposite",x)
        val[x] = l>0
    while True:
        before = len(val)
        for cl in seeds:
            if any(val.get(abs(l)) == (l>0) for l in cl if abs(l) in val):
                continue
            unknown = [l for l in cl if abs(l) not in val]
            if not unknown:
                return None,hist,("clause",cl)
            if len(unknown) == 1 and unknown[0] > 0:
                l = unknown[0]
                val[l] = True
                hist.append((l,cl))
        if len(val) == before:
            break
    model = {j:val.get(j,False) for j in paid}
    if not all(any(model[abs(l)] == (l>0) for l in cl) for cl in seeds):
        raise ValueError("input does not leave a Horn formula")
    return model,hist,None


def signed(out,l):
    return l-1 if l > 0 else out.N(-l-1)


def use_chain(local,seed,refs,raw):
    source,ants,tail = seed
    a = refs[raw[source]]
    for h in ants:
        a = local.mp(a,refs[h])
    if tail != local.f:
        a = local.mp(refs[local.N(tail)],a)
    assert local.at(a) == local.f
    return a


def leaf(out,seeds,initial_lits,history,conflict):
    p = Hilbert(out.d)
    raw = {seed[0]:out.at(seed[0]) for seed in seeds.values()}
    needed = {seeds[cl][0] for _,cl in history}
    if conflict[0] == "clause":
        needed.add(seeds[conflict[1]][0])
    refs = {raw[r]:p.assume(raw[r]) for r in needed}
    for l in initial_lits:
        h = signed(p,l)
        refs[h] = p.assume(h)
    if conflict[0] == "opposite":
        a = conflict[1]-1
        p.mp(refs[p.N(a)],refs[a])
        return p
    for l,cl in history:
        a = l-1
        mini = Hilbert(out.d)
        seed = seeds[cl]
        needed_ordinary = {raw[seed[0]],*seed[1]}
        if seed[2] != p.f:
            needed_ordinary.add(p.N(seed[2]))
        subrefs = {h:mini.assume(h) for h in needed_ordinary}
        use_chain(mini,seed,subrefs,raw)
        nn = p.splice(mini.discharge(p.N(a)),refs)
        refs[a] = p.dne(nn,a)
    use_chain(p,seeds[conflict[1]],refs,raw)
    return p


def split(out,a,left,right):
    # left assumes Not a; right assumes a. No earlier global theorem proof is copied.
    left = left.discharge(out.N(a))
    right = right.discharge(a)
    p = Hilbert(out.d)
    stubs = {f[1] for block in (left,right) for r,f,refs in block.rows if r == -1}
    refs = {h:p.assume(h) for h in stubs}
    nneg = p.splice(left,refs)
    neg = p.splice(right,refs)
    p.mp(neg,p.dne(nneg,a))
    return p


def query(out,seeds,paid,backdoor,wanted=None):
    blocks = []
    initial = [] if wanted is None else [-wanted]
    for values in product((False,True),repeat=len(backdoor)):
        literals = initial+[j if bit else -j for j,bit in zip(backdoor,values)]
        model,history,conflict = branch(seeds,paid,literals)
        if model is not None:
            return None,model
        blocks.append(leaf(out,seeds,literals,history,conflict))
    for j in reversed(backdoor):
        blocks = [split(out,j-1,blocks[i],blocks[i+1]) for i in range(0,len(blocks),2)]
    result = blocks[0]
    if wanted is not None:
        result = result.discharge(out.N(wanted-1))
    refs = {out.at(r):r for r,_,_ in seeds.values()}
    r = out.splice(result,refs)
    if wanted is not None:
        r = out.dne(r,wanted-1)
    return r,None


def horn_phase(d,visible,cap,goal=None):
    out,seeds,paid,gens = initial(d,visible)
    backdoor = cover(seeds)
    if len(backdoor) > cap:
        return out,None,{"status":"backdoor too large","backdoor":len(backdoor)}
    if goal is not None and goal+1 not in paid:
        raise ValueError("unpaid query")
    queries = 0
    while True:
        before = len(seeds)
        queries += 1
        row,model = query(out,seeds,paid,backdoor,None if goal is None else goal+1)
        if row is not None:
            expected = out.f if goal is None else goal
            if out.at(row) != expected or not check_proof(out.d,out.rows[:row+1],("Th",expected)):
                raise AssertionError("original Horn replay")
            return out,row,{"status":"proved","backdoor":len(backdoor),"queries":queries,"clauses":len(seeds)}
        for a,x,q in gens:
            if (q,) in seeds:
                continue
            queries += 1
            pr,other = query(out,seeds,paid,backdoor,a)
            if pr is not None:
                assert out.d.nodes[q-1] == ("Q",x,a-1)
                line = out.emit(R["GEN"],q-1,(pr,))
                seeds[(q,)] = line,(),q-1
        if len(seeds) == before:
            return out,None,{"status":"saturated","backdoor":len(backdoor),"queries":queries,"clauses":len(seeds)}
