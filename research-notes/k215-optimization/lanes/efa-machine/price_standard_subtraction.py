"""Separate20-row variant using ordinary recursive subtraction equations.
Does not change the frozen efa_sum.py or its source artifacts.
"""
from pathlib import Path
from hashlib import sha256
import json
import price_efa_sum as old
m,q,sp,s=old.m,old.q,old.sp,old.s
C=lambda a,b:('C',a,b)
P=lambda a,b:('P',a,b)
E=lambda a,b:('E',a,b)
Z,S,L,R,U='0','1','5','9','17'
I=P(L,R);one=C(S,Z);pred=C(U,P(I,one))
axes=list(old.axes)
axes[11]=E(C(U,P(L,C(S,R))),C(pred,U))
axes[12]=E(P(C(pred,Z),C(pred,S)),P(Z,I))

def main():
    groups=[[m.mac[t] for t in q.tokens(formula)] for formula in axes]
    shapes={'balanced_axioms':q.balance([q.balance(g) for g in groups]),
            'serial_axioms':sp.serial([sp.serial(g) for g in groups])}
    results=[];trees={}
    for name,emitter in shapes.items():
        tree=m.build(emitter);trees[name]=tree
        results.append({'shape':name,'source_metrics':s.metrics(tree),
                        'emitter_metrics':s.metrics(emitter)})
    valid=[r for r in results if r['source_metrics']['maximum_zero_run']<=6]
    best=min(valid,key=lambda r:r['source_metrics']['dag_nodes'])
    rows=s.sites(trees[best['shape']]);cfg,checks=s.graph_arithmetic(rows)
    assert cfg==s.graph_intervals(rows)
    raw=(json.dumps(rows,separators=(',',':'))+'\n').encode('ascii')
    out={'status':'SEPARATE_STANDARD_SUBTRACTION_SOURCE_ONLY','schemas':20,
         'modified_rows':[11,12],'frozen_baseline_modified':False,
         'variants':results,'best_zero6':best,'source_sha256':sha256(raw).hexdigest(),
         'CFG_checks':checks,'state_count':None,'full_EFA_reverse_proof':False}
    here=Path(__file__).parent
    (here/'efa-standard-subtraction.sites.json').write_bytes(raw)
    (here/'efa-standard-subtraction-formulas.json').write_text(json.dumps(axes,indent=2)+'\n')
    (here/'efa-standard-subtraction-price.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out))

if __name__=='__main__':main()
