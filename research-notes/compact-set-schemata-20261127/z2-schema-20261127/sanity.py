"""Finite adversarial checks on exactly the two-member seed and pair coding."""
import json
from pathlib import Path

# Object 0 is empty. Object 1 is a Quine atom and its own sole member.
members=(frozenset(),frozenset([1]))
def pair_in_c(c, x, y):
    return any(members[z]=={x,y} for z in members[c])
assert len(set(members))==2
assert all(frozenset(x for x in members[b] if mask>>x & 1) in members
           for b in range(2) for mask in range(4))
assert members[1] and all(pair_in_c(1,x,y) for x in members[1] for y in members[1])
assert not any(len(row)>=2 for row in members)
# HF labels are binary membership masks.  A singleton has code 2**x.
def upair(x,y): return (1<<x)|(1<<y)
def ordered(x,y): return upair(upair(x,x),upair(x,y))
values={(x,y):ordered(x,y) for x in range(6) for y in range(6)}
assert len(set(values.values()))==len(values)
# Equality of singleton/set membership must survive repeated inputs.
assert all(ordered(x,x)==1<<(1<<x) for x in range(6))
report={"quine_model":"satisfies extensionality, every full separation instance, and nonempty internally pair-closed c; violates two-member seed",
        "checked_all_subsets_per_bound":True,"kur_pair_samples":len(values)}
Path(__file__).with_name("sanity.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report))
