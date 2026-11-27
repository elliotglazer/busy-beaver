"""Finite multimodal closure of paid formulas with bounded paid boxes per variable label."""
from itertools import combinations,product
from clause_hilbert import Hilbert,R
from horn_backdoor import branch,canonical,cover,initial,leaf,query,split
from unpaid_universals import cover_vacuity
from live_interface import Objects,check_proof
from theorem_bank import validate_dictionary


def conditional(out,seeds,paid,bk,antecedents,target):
    base = list(antecedents)+[-target]
    blocks = []
    for choices in product((False,True),repeat=len(bk)):
        signs = base+[j if b else -j for j,b in zip(bk,choices)]
        model,hist,conflict=branch(seeds,paid,signs)
        if model is not None:
            return None,model
        blocks.append(leaf(out,seeds,signs,hist,conflict))
    for j in reversed(bk):
        blocks = [split(out,j-1,blocks[i],blocks[i+1]) for i in range(0,len(blocks),2)]
    result = blocks[0].discharge(out.N(target-1))
    result.dne(len(result.rows)-1,target-1)
    for a in reversed(antecedents):
        result = result.discharge(a-1)
    stubs = {out.at(r):r for r,_,_ in seeds.values()}
    return out.splice(result,stubs),None


def modalize(out,x,body_theorem,boxes,target):
    h = out.at(body_theorem)
    root = out.d.intern(("Q",x,h))
    fact=out.emit(R["GEN"],root,(body_theorem,))
    temp=Hilbert(out.d)
    current=temp.assume(root)
    for q in boxes:
        _,xx,a=out.d.nodes[q-1]
        tag,a0,tail=out.d.nodes[h]
        assert xx==x and tag=="I" and a==a0
        left=out.d.intern(("Q",x,h))
        right=out.d.intern(("Q",x,tail))
        qk=temp.emit(R["QK"],temp.I(left,temp.I(q-1,right)))
        current=temp.mp(temp.mp(qk,current),temp.assume(q-1))
        h=tail
    assert temp.at(current)==target-1
    for q in reversed(boxes):
        temp=temp.discharge(q-1)
    return out.splice(temp,{root:fact})


def items(groups):
    for x,pairs in groups.items():
        for length in range(len(pairs)+1):
            for combo in combinations(pairs,length):
                antecedents=tuple(a for q,a in combo)
                boxes=tuple(q for q,a in combo)
                for q,b in pairs:
                    if q not in boxes:
                        yield x,boxes,antecedents,q,b


def witness_frame(seeds,paid,bk,groups):
    def model(required):
        for bits in product((False,True),repeat=len(bk)):
            signs=list(required)+[j if b else -j for j,b in zip(bk,bits)]
            v,_,_=branch(seeds,paid,signs)
            if v is not None:
                return v
        return None
    worlds,by_bits=[],{}
    def remember(v):
        if v is None:
            raise AssertionError("stationary modal witness missing")
        wire=tuple(v[j] for j in sorted(paid))
        if wire not in by_bits:
            by_bits[wire]=len(worlds)
            worlds.append(v)
        return by_bits[wire]
    remember(model(()))
    witness={}
    for x,boxes,aa,q,b in items(groups):
        cl=canonical([*(-a for a in boxes),q])
        if cl not in seeds:
            witness[x,boxes,q]=remember(model([*aa,-b]))
    edges={}
    for x,pairs in groups.items():
        relation=[]
        for v in worlds:
            pos=tuple(q for q,a in pairs if v[q])
            targets={witness[x,pos,q] for q,b in pairs if not v[q]}
            relation.append(tuple(sorted(targets)))
        edges[x]=relation
    for x,pairs in groups.items():
        for i,v in enumerate(worlds):
            for q,a in pairs:
                assert v[q] == all(worlds[j][a] for j in edges[x][i])
    return worlds,edges


def modal_phase(d,paid,backdoor_cap,shell_cap,goal=None):
    validate_dictionary(d)
    full=Objects()
    for j,node in enumerate(d.nodes):
        assert full.intern(node)==j
    cover_vacuity(full,paid)
    out,seeds,paid,gens=initial(full,paid)
    bk=cover(seeds)
    groups={}
    for a,x,q in gens:
        groups.setdefault(x,[]).append((q,a))
    for pairs in groups.values():
        pairs.sort()
    peak=max((len(pairs) for pairs in groups.values()),default=0)
    if peak>shell_cap or len(bk)>backdoor_cap:
        return out,None,None,{"status":"cap exceeded","boxes":peak,"backdoor":len(bk)}
    if goal is not None and goal+1 not in paid:
        raise ValueError("unpaid goal")
    count=0
    while True:
        before=len(seeds)
        r,_=query(out,seeds,paid,bk,None if goal is None else goal+1)
        if r is not None:
            assert check_proof(out.d,out.rows[:r+1],("Th",out.f if goal is None else goal))
            return out,r,None,{"status":"proved","lemmas":count,"boxes":peak,"backdoor":len(bk)}
        for x,boxes,aa,q,b in items(groups):
            cl=canonical([*(-v for v in boxes),q])
            if cl in seeds:
                continue
            p,_=conditional(out,seeds,paid,bk,aa,b)
            if p is not None:
                m=modalize(out,x,p,boxes,q)
                seeds[cl]=m,tuple(j-1 for j in boxes),q-1
                count+=1
        if len(seeds)==before:
            frame=witness_frame(seeds,paid,bk,groups)
            return out,None,frame,{"status":"saturated","lemmas":count,"boxes":peak,"backdoor":len(bk)}
