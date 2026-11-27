"""Check partitions of paid boxes into chains of genuine initial Horn clauses."""
from horn_backdoor import canonical, cover, initial
from lazy_modal import lazy_phase
from minor_completion import Objects,obj,put_tree,q
from clause_checks import apply_two
from unpaid_universals import cover_vacuity


def certified_query_bound(seeds, gens, chains, width):
    groups={}
    for a,x,p in gens:
        groups.setdefault(x,set()).add(p)
    if set(chains)!=set(groups):
        raise ValueError("binder partition mismatch")
    total=sum(len(p) for p in groups.values())
    keys=0
    for x,parts in chains.items():
        if len(parts)>width or any(not group for group in parts):
            raise ValueError("invalid chain width")
        flat=[j for group in parts for j in group]
        if len(flat)!=len(set(flat)) or set(flat)!=groups[x]:
            raise ValueError("box partition mismatch")
        masks=1
        for group in parts:
            masks*=len(group)+1
            for left,right in zip(group,group[1:]):
                if canonical((-left,right)) not in seeds:
                    raise ValueError("missing seeded implication")
        keys+=len(flat)*masks
    return (keys+1)*(1+total*(keys+1))


def run(n):
    x=0
    u,v=q.Var(x),q.Var(1)
    d=Objects()
    forms=[q.F]
    boxes=[]
    for i in range(n):
        a=q.Eq(u,v)
        box=q.All(x,a)
        forms.extend((a,box))
        boxes.append(put_tree(d,obj(box))+1)
        if i+1<n:
            tail=apply_two(d,q.EQ_AXIOMS[3],u,v)
            b=q.Eq(q.Succ(u),q.Succ(v))
            assert tail==q.Imp(a,b)
            theory=q.All(x,tail)
            pair=q.Imp(box,q.All(x,b))
            for form in (theory,pair,q.Imp(theory,pair)):
                put_tree(d,obj(form))
        u,v=q.Succ(u),q.Succ(v)
    paid={put_tree(d,obj(form))+1 for form in forms}
    cover_vacuity(d,paid)
    out,seeds,values,gens=initial(d,paid)
    label=d.nodes[boxes[0]-1][1]
    bound=certified_query_bound(seeds,gens,{label:[boxes]},1)
    assert bound==(n*(n+1)+1)*(1+n*(n*(n+1)+1))
    backdoor=cover(seeds)
    assert not backdoor
    _,_,frame,stats=lazy_phase(d,paid,0,bound)
    assert frame is not None and stats["queries"]<=bound
    for invalid,w in (({label:[boxes[:-1]]},1),({label:[boxes,boxes]},2),
                      ({label:[boxes]},0),({},1)):
        try:
            certified_query_bound(seeds,gens,invalid,w)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid partition accepted")
    dropped=dict(seeds)
    del dropped[canonical((-boxes[0],boxes[1]))]
    try:
        certified_query_bound(dropped,gens,{label:[boxes]},1)
    except ValueError:
        pass
    else:
        raise AssertionError("missing implication accepted")
    print(n,"genuinely seeded same-binder boxes in one chain;",len(out.rows),"ground input rows;",
          "bound",bound,"actual",stats)

if __name__=="__main__":
    run(12)
