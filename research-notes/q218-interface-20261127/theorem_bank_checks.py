"""Bounded checks of named cross-fragment theorem reuse and anonymous local major premises."""
from interface_checks import BY_NAME
from theorem_bank import START, Objects, cost, explore, phases, replay_modules, transition


def import_tree(d,tree):
    return d.intern((tree[0],*(import_tree(d,ch) for ch in tree[1:])))


def proof_size(d,known,path):
    state = START
    peak = cost(state)
    for op in path:
        state = transition(d,known,state,op)
        assert state is not None,op
        peak = max(peak,cost(state))
    return peak,state


def ordinary_bank(depth):
    d = Objects()
    f = d.ids[("F",)]
    seed = d.intern(("I",f,f))
    seed_path = [("import",seed),("derive",BY_NAME["EF"],(0,),())]
    modules = [(seed,seed_path,0)]
    known = {seed}
    largest = proof_size(d,set(),seed_path)[0]
    old = seed
    for k in range(depth):
        # Retain an arbitrary former theorem also as an antecedent. Past bank proofs
        # need not be replayed merely to use their root as an object identifier.
        ante = seed if k%2 else old
        target = d.intern(("I",ante,old))
        path = [("import",old),("hyp",0),("import",target),
                ("new","I",0,1),("derive",BY_NAME["K"],(2,),()),
                ("derive",BY_NAME["MP"],(1,),(1,0))]
        peak,state = proof_size(d,known,path)
        largest = max(largest,peak)
        modules.append((target,path,2))
        known.add(target)
        old = target
    # Reopen the first and last theorem in a new module with fresh slots. Test actual
    # two-premise MP with inputs from different prior fragments.
    major = d.intern(("I",old,seed))
    add_major = [("import",seed),("hyp",0),("import",major),("new","I",0,1),
                 ("derive",BY_NAME["K"],(2,),()),("derive",BY_NAME["MP"],(1,),(1,0))]
    modules.append((major,add_major,2))
    known.add(major)
    cross = [("import",major),("hyp",0),("import",old),("hyp",1),("import",seed),
             ("derive",BY_NAME["MP"],(2,),(0,1))]
    final,st = proof_size(d,known,cross)
    # Append a new uniquely named theorem to export this local proof legitimately.
    fresh = d.intern(("I",f,seed))
    cross += [("import",fresh),("new","I",2,3),("derive",BY_NAME["K"],(4,),()),
              ("derive",BY_NAME["MP"],(3,),(3,2))]
    largest = max(largest,final,proof_size(d,known,cross)[0])
    modules.append((fresh,cross,4))
    ground,rows,proofs = replay_modules(d,modules)
    assert len(rows) == 2*depth+6 and len(proofs) == depth+3
    return d,rows,modules,largest


def malformed_dictionary_checks():
    malformed = [(("Th",0),), (("I",0),), (("S",2),), (("S",3),("S",2)),
                 (("V",-1),), (("S",True),), (("F",),)]
    for records in malformed:
        d = Objects()
        for node in records:
            d.nodes.append(node)
            d.ids[node] = len(d.nodes)-1
        for run in (lambda: explore(d,set(),10),lambda: phases(d,10),lambda: replay_modules(d,[])):
            try:
                run()
            except ValueError:
                pass
            else:
                raise AssertionError(("invalid dictionary accepted",records))
    d = Objects()
    d.ids[("F",)] = 0
    try:
        phases(d,10)
    except ValueError:
        pass
    else:
        raise AssertionError("tampered dictionary index accepted")
    print("seven malformed dictionary families rejected at all three entry points; index corruption rejected")


def main():
    malformed_dictionary_checks()
    for depth in (8,32,128):
        d,rows,modules,peak = ordinary_bank(depth)
        print(depth,"modules of weakening;",len(rows),"original rows;",len(d.nodes),"names;",peak,"peak bits")
    d = Objects()
    f = d.ids[("F",)]
    ff = d.intern(("I",f,f))
    path = [("import",ff),("hyp",0)]
    assert transition(d,set(),proof_size(d,set(),path[:1])[1],path[-1]) is None
    state = proof_size(d,set(),[("new","F"),("mark",0)])[1]
    assert state[1] == (f,)
    # A stale anonymous edge cannot be certified from a coincidentally reused slot.
    st = proof_size(d,set(),[("new","F"),("new","I",0,0),("drop_obj",0),("import",f)])[1]
    assert transition(d,set(),st,("mark",0)) is None
    # Named child identities from different imports agree. Wrong global identity fails.
    a = d.intern(("I",ff,f))
    bad = [("import",ff),("import",a),("new","I",0,1)]
    st = proof_size(d,set(),bad)[1]
    assert transition(d,set(),st,("derive",BY_NAME["K"],(2,),())) is None
    try:
        replay_modules(d,[(ff,path,0)])
    except ValueError:
        pass
    else:
        raise AssertionError("circular hypothesis")
    small = Objects()
    f = small.ids[("F",)]
    seed = small.intern(("I",f,f))
    mini = [("import",seed),("derive",BY_NAME["EF"],(0,),())]
    cap = proof_size(small,set(),mini)[0]
    success,receipts,sizes = phases(small,cap)
    assert not success and seed in {j for j,_,_ in receipts}
    replay_modules(small,receipts)
    print("complete capped saturation",cap,"bits,",sizes,"states by round; circular/stale/wrong-ID cases rejected")

if __name__ == "__main__":
    main()
