"""Measure the 352-state checkpoint using its literal map and saved axiom word."""
from zschema import *
import json
from collections import defaultdict
from frozen_formula import formula
from price import clean

def count():
    packet=DONOR/'direct/best'
    meta=json.loads((packet/'power.json').read_bytes())
    m=json.loads((packet/'power-map.json').read_bytes())
    groups=defaultdict(set)
    for q,f in m['projection'].items():
        if int(q)!=192:groups[f].add(int(q))
    native={f for f,old in groups.items() if any(q<192 for q in old)}
    splice=set(groups)-native
    mixed={f for f in native if any(q>=193 for q in groups[f])}
    donor_ids={q for old in groups.values() for q in old if q<192}
    tree=clean(formula('power',True))
    def un_not(r):assert r[0]=='I' and r[2]==1;return r[1]
    def un_and(r):
        node=un_not(r);return node[1],un_not(node[2])
    imp=un_not(tree);v1=imp[1];v2=imp[2][1]
    sym,sets=un_and(un_not(imp[2][2]))
    ext,rest=un_and(sets);inf,power=un_and(rest)
    counts={n:len(assemble(t)) for n,t in [('equality vacuity',v1),('membership vacuity',v2),('symmetry',sym),('extensionality',ext),('infinity',inf),('power filter',power)]}
    counts['joining connectives']=len(assemble(tree))-sum(counts.values())
    assert len(groups)==meta['states'] and sum(counts.values())==795
    return dict(donor_states=192,final_states=len(groups),classes_containing_donor_ids=len(native),
        splice_only_classes=len(splice),classes_with_both=len(mixed),different_represented_old_working_ids=len(donor_ids),
        original_suffix_ops=141,new_suffix_ops=counts,untrimmed=meta['untrimmed'])
if __name__=='__main__':print(json.dumps(count(),indent=2))
