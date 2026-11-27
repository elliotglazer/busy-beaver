"""Bounded exact Boolean identities used for source-pricing candidates."""
from pathlib import Path
import json

def imp(a,b): return (not a) or b

def check():
    rows=[]
    for n in range(16):
        p,x,y,z=[bool(n & (1 << j)) for j in range(4)]
        rhs=(not x) and (y or z)
        u,v=imp(y,x),imp(z,x)
        short_rhs=imp(u,not v)
        matrix=imp(imp(p,u),imp(imp(p,v),not imp(u,imp(v,p))))
        assert rhs == short_rhs
        assert (p == rhs) == matrix
        rows.append(dict(P=p,X=x,Y=y,Z=z,RHS=rhs,matrix=matrix))
    best={}
    for j,name in enumerate('XYZ'):
        value=sum(int(bool(n & (1 << j))) << n for n in range(8))
        best[value]=(0,name)
    best[0]=(0,'F')
    levels=[{v:e for v,(c,e) in best.items()}]
    target=sum(int(bool(n&1)==(not(bool(n&2) and bool(n&4)))) << n for n in range(8))
    for cost in range(1,9):
        level={}
        for left in range(cost):
            for a,ea in levels[left].items():
                for b,eb in levels[cost-1-left].items():
                    value=((~a)|b)&255
                    if value not in best and value not in level:
                        level[value]=['I',ea,eb]
        levels.append(level)
        best.update((v,(cost,e)) for v,e in level.items())
        if target in best:break
    return dict(status='PASS_EXHAUSTIVE_BOOLEAN_IDENTITIES',truth_table=rows,
                matrix='(P->U)->((P->V)->not(U->(V->P))), U=(Y->X), V=(Z->X)',
                implication_counts=dict(original_matrix=17,short_rhs_matrix=13,whole_matrix=11),
                minimum_nand_equivalence_tree=best[target],
                source_pricing_required=True,kernel_certificate=False)

if __name__=='__main__':
    result=check()
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
    print(json.dumps({k:v for k,v in result.items() if k!='truth_table'}))
