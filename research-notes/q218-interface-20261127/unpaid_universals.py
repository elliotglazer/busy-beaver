"""Interpret unrepresented universals as true at theorem-level finite countermodels."""
from horn_models import stationary
from minor_completion import Objects,frozen_types,put_tree,obj,q
from theorem_bank import validate_dictionary


def cover_vacuity(d,paid):
    # paid uses the same one-based gate names as the clause phases.
    validate_dictionary(d)
    sorts,_ = frozen_types(d.nodes)
    active = {i-1 for i in paid}
    if d.ids[("F",)] not in active or any(type(i) is not int or not 0 <= i < len(sorts) or sorts[i] != "f" for i in active):
        raise ValueError("invalid active formula set")
    heads = []
    for i in sorted(active):
        tag,*children = d.nodes[i]
        required = children if tag == "I" else children[1:] if tag == "Q" else ()
        if any(c not in active for c in required):
            raise ValueError("a paid formula child is missing")
        if tag == "Q":
            a = children[1]
            heads.append(d.intern(("I",a,i)))
    return heads


def row_truth(d,paid,family,rows):
    q.check_fields(q.proof_fields(rows),require_refutation=False)
    # Make no changes to the original paid dictionary.
    ground = Objects()
    for j,node in enumerate(d.nodes):
        if ground.intern(node) != j:
            raise ValueError("invalid dictionary")
    roots = []
    for _,formula,_ in rows:
        # Parse the explicit supplied syntax iteratively instead of unfolding a global gate DAG.
        fields = q.tokens(formula)
        venue = q.Arena(fields)
        root = venue.parse(0,len(fields),"f")
        ids = []
        tags = {"z":"Z","s":"S","+":"A","*":"M","f":"F","e":"E","i":"I"}
        for n in venue.nodes:
            kids = [ids[k] for k in n.children]
            if n.tag in ("v","q"):
                from horn import num
                label = put_tree(ground,num(n.label))
                ids.append(ground.intern((("V" if n.tag == "v" else "Q"),label,*kids)))
            else:
                ids.append(ground.intern((tags[n.tag],*kids)))
        roots.append(ids[root])
    count = len(family)
    vectors = []
    for j,(tag,*children) in enumerate(ground.nodes):
        k = j+1
        if tag == "F":
            value = (False,)*count
        elif tag == "I":
            a,b=children
            value=tuple(not x or y for x,y in zip(vectors[a],vectors[b]))
        elif tag in ("E","Q") and k in paid:
            value=tuple(v[k] for v in family)
        elif tag == "Q":
            value=(True,)*count
        else:
            value=(False,)*count
        if k in paid and value != tuple(v[k] for v in family):
            raise ValueError("assignment violates paid formula semantics")
        vectors.append(value)
    return [vectors[j] for j in roots]
