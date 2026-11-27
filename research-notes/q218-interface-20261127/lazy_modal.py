"""Modal saturation over reachable worlds, with a polynomial simultaneous deduction printer."""
from itertools import product
from clause_hilbert import Hilbert, R
from horn_backdoor import branch, canonical, cover, initial, leaf, query, split
from live_interface import Objects, check_proof
from theorem_bank import validate_dictionary
from unpaid_universals import cover_vacuity


def multi_mp(out, context, antecedent, result):
    # H(A -> B) -> (HA -> HB), where H prefixes the same implication context.
    u, v, w = out.I(antecedent, result), antecedent, result
    proof = out.ident(u)
    for h in reversed(context):
        hu, hv, hw = out.I(h, u), out.I(h, v), out.I(h, w)
        vw = out.I(v, w)
        hvw = out.I(h, vw)
        lifted = out.lift(h, proof)
        s1 = out.emit(R["S"], out.I(out.at(lifted), out.I(hu, hvw)))
        first = out.mp(s1, lifted)
        s2 = out.emit(R["S"], out.I(hvw, out.I(hv, hw)))
        second = out.lift(hu, s2)
        s3 = out.emit(R["S"], out.I(out.at(second), out.I(out.at(first), out.I(hu, out.I(hv, hw)))))
        proof = out.mp(out.mp(s3, second), first)
        u, v, w = hu, hv, hw
    return proof


def deduct_many(local, context):
    if len(context) <= 2:
        for h in reversed(context):
            local = local.discharge(h)
        return local
    out = Hilbert(local.d)
    previous = []
    projections, schemas = {}, {}
    for rule, (_, a), refs in local.rows:
        if rule == -1 and a in context:
            if a not in projections:
                i = context.index(a)
                mini = Hilbert(out.d)
                line = mini.assume(a)
                for h in reversed(context[i+1:]):
                    line = mini.lift(h, line)
                line = out.splice(mini.discharge(a), {})
                for h in reversed(context[:i]):
                    line = out.lift(h, line)
                projections[a] = line
            line = projections[a]
        elif rule == R["MP"]:
            m, p = refs
            body = local.at(p)
            key = body, a
            if key not in schemas:
                schemas[key] = multi_mp(out, context, body, a)
            line = out.mp(out.mp(schemas[key], previous[m]), previous[p])
        else:
            if refs:
                raise ValueError("a referenced nonpropositional row needs a global theorem stub")
            line = out.emit(rule, a)
            for h in reversed(context):
                line = out.lift(h, line)
        previous.append(line)
    # Callers use the last row as the result even when a cached projection is reused.
    if previous[-1] != len(out.rows) - 1:
        line = previous[-1]
        out.mp(out.ident(out.at(line)), line)
    return out


def required_model(seeds, paid, backdoor, required):
    for bits in product((False, True), repeat=len(backdoor)):
        signs = [j if bit else -j for j, bit in zip(backdoor, bits)]
        model, _, _ = branch(seeds, paid, [*required, *signs])
        if model is not None:
            return model
    return None


def conditional(out, seeds, paid, backdoor, antecedents, target):
    packets = []
    for bits in product((False, True), repeat=len(backdoor)):
        signs = [*antecedents, -target, *(j if b else -j for j,b in zip(backdoor,bits))]
        model, history, conflict = branch(seeds, paid, signs)
        if model is not None:
            raise ValueError("conditional query has a countermodel")
        packets.append(leaf(out, seeds, signs, history, conflict))
    for j in reversed(backdoor):
        packets = [split(out,j-1,packets[i],packets[i+1]) for i in range(0,len(packets),2)]
    local = packets[0].discharge(out.N(target-1))
    local.dne(len(local.rows)-1, target-1)
    local = deduct_many(local, tuple(a-1 for a in antecedents))
    return out.splice(local, {out.at(r): r for r,_,_ in seeds.values()})


def lift_boxes(out, x, proof, boxes, target):
    h = out.at(proof)
    root = out.d.intern(("Q",x,h))
    fact = out.emit(R["GEN"],root,(proof,))
    local = Hilbert(out.d)
    cur = local.assume(root)
    for q in boxes:
        _, xx, a = out.d.nodes[q-1]
        tag, lhs, tail = out.d.nodes[h]
        assert xx == x and tag == "I" and a == lhs
        left = out.d.intern(("Q",x,h))
        right = out.d.intern(("Q",x,tail))
        qk = local.emit(R["QK"],local.I(left,local.I(q-1,right)))
        cur = local.mp(local.mp(qk,cur),local.assume(q-1))
        h = tail
    assert local.at(cur) == target-1
    return out.splice(deduct_many(local,tuple(q-1 for q in boxes)),{root:fact})


def lazy_phase(d, visible, backdoor_cap, query_cap, goal=None):
    validate_dictionary(d)
    full = Objects()
    for j,node in enumerate(d.nodes):
        assert full.intern(node) == j
    cover_vacuity(full,visible)
    out,seeds,paid,gens = initial(full,visible)
    backdoor = cover(seeds)
    if goal is not None and goal+1 not in paid:
        raise ValueError("unpaid goal")
    groups = {}
    for a,x,q in gens:
        groups.setdefault(x,[]).append((q,a))
    for pairs in groups.values():
        pairs.sort()
    stats = {"queries":0,"lemmas":0,"worlds_built":0,"backdoor":len(backdoor)}
    def finish(state, proof=None, frame=None):
        return out,proof,frame,dict(stats,status=state)
    if len(backdoor)>backdoor_cap:
        return finish("backdoor cap")
    while stats["queries"] < query_cap:
        stats["queries"] += 1
        required = () if goal is None else (-(goal+1),)
        first = required_model(seeds,paid,backdoor,required)
        if first is None:
            row,_ = query(out,seeds,paid,backdoor,None if goal is None else goal+1)
            wanted = out.f if goal is None else goal
            assert check_proof(out.d,out.rows[:row+1],("Th",wanted))
            return finish("proved",row)
        worlds, ids = [], {}
        edges = {x:[] for x in groups}
        def register(model):
            key = tuple(model[j] for j in sorted(paid))
            if key not in ids:
                ids[key] = len(worlds)
                worlds.append(model)
                stats["worlds_built"] += 1
            return ids[key]
        register(first)
        changed = False
        for model in worlds:
            for x,pairs in groups.items():
                boxes = tuple(q for q,a in pairs if model[q])
                bodies = tuple(a for q,a in pairs if model[q])
                successors = set()
                for q,b in pairs:
                    if model[q]:
                        continue
                    if stats["queries"] >= query_cap:
                        return finish("query cap")
                    stats["queries"] += 1
                    other = required_model(seeds,paid,backdoor,[*bodies,-b])
                    if other is not None:
                        successors.add(register(other))
                        continue
                    proof = conditional(out,seeds,paid,backdoor,bodies,b)
                    row = lift_boxes(out,x,proof,boxes,q)
                    clause = canonical([-v for v in boxes]+[q])
                    assert clause is not None and clause not in seeds
                    seeds[clause] = row,tuple(j-1 for j in boxes),q-1
                    stats["lemmas"] += 1
                    changed = True
                    break
                if changed:
                    break
                edges[x].append(tuple(sorted(successors)))
            if changed:
                break
        if not changed:
            for x,pairs in groups.items():
                for i,model in enumerate(worlds):
                    assert all(model[q]==all(worlds[k][a] for k in edges[x][i]) for q,a in pairs)
            return finish("frame",frame=(worlds,edges))
    return finish("query cap")
