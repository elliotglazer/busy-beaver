"""Compare named-only Horn closure to the cross-row mixed-object phase."""
from seeded_bank import compute_seed, replay_seeded, seeded_phase
from theorem_bank_checks import BY_NAME, Objects, import_tree, proof_size
from horn import obj,q


def main():
    d = Objects()
    d.intern(("Z",))
    a = import_tree(d,obj(q.EQ_AXIOMS[0]))
    p = import_tree(d,obj(q.Eq(q.Var(17),q.Var(18))))
    target = d.intern(("I",p,a))
    chart,seed = compute_seed(d)
    assert a in seed and target not in seed
    path = [("import",a),("hyp",0),("import",target),("new","I",0,1),
            ("derive",BY_NAME["K"],(2,),()),("derive",BY_NAME["MP"],(1,),(1,0))]
    assert ("I",a,target) not in d.ids
    peak,_ = proof_size(d,seed,path)
    ground,proof,bank = replay_seeded(d,chart,[(target,path,2)])
    assert proof[bank[target]][1] == ("Th",target) and len(proof) == len(chart.rows)+2
    print("target absent from full named-only chart, then obtained with anonymous K major:",
          len(d.nodes),"named nodes,",peak,"local bits, 2 original rows after seed")
    # Named complex UI uses the original full auxiliary-chart recursion, with no local mark stack.
    x,y = q.Var(0),q.Var(7)
    t = q.Add(q.Var(19),q.Succ(q.Z))
    aa = q.All(7,q.Eq(q.Mul(x,y),q.Succ(x)))
    bb = q.All(7,q.Eq(q.Mul(t,y),q.Succ(t)))
    end = q.Imp(q.All(0,aa),bb)
    pos = import_tree(d,obj(end))
    chart,seed = compute_seed(d)
    assert pos in seed
    proof = chart.proof(("Th",pos))
    assert any(RULES[r][0] == "sf-Q" for r,_,_ in proof)
    print("named nonvacuous open UI seeded from",len(proof),"original rows")
    small = Objects()
    f = small.ids[("F",)]
    small.intern(("I",f,f))
    chart,success,mods,counts = seeded_phase(small,12)
    assert not success and len(counts) == 1 and not mods
    replay_seeded(small,chart,mods)
    print("full 12-bit seeded phase visited",counts,"states")

if __name__ == "__main__":
    from theorem_bank import RULES
    main()
