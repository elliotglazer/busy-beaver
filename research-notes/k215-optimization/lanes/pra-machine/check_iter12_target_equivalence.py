"""Conditional target equivalence. No assumptions added to production search."""
import json
from pathlib import Path
import pra_iter_horn12 as h

class ConditionalProof(h.Proof):
    def __init__(self,assumption):
        self.steps=[['ASSUMPTION',assumption]]
        self.values=[assumption]
    def add(self,ins):
        if ins[0]==0:
            value=h.axiom(*ins[1:])
        else:
            assert ins[0]==1 and ins[1]<len(self.values) and ins[2]<len(self.values)
            major,minor=self.values[ins[1]],self.values[ins[2]]
            assert major%2==0
            a,value=h.unpair(major//2);assert a==minor
        assert value is not None
        self.steps.append(ins);self.values.append(value)
        return len(self.steps)-1


def solve():
    q=ConditionalProof(h.E(h.Z,h.C(h.S,h.Z)))
    z_to_sz=0
    stepfn=h.S
    zbase=q.ax(2,h.B)
    zstep=q.trans(q.ax(2,h.T),z_to_sz)
    zsol=q.unique(zbase,zstep,h.Z,h.Z,stepfn)
    lbase=q.ax(3,h.Z,h.ID)
    lstep=q.ax(3,h.C(h.S,h.L),h.R)
    lsol=q.unique(lbase,lstep,h.L,h.Z,stepfn)
    l_eq_z=q.trans(lsol,q.sym(zsol))
    arg=h.P(h.ID,h.Z)
    i_eq_z=q.trans(q.trans(q.sym(q.ax(3,h.ID,h.Z)),q.congr(9,l_eq_z,arg)),q.ax(2,arg))
    s_eq_z=q.trans(q.trans(q.sym(q.ax(1,h.S)),q.congr(10,i_eq_z,h.S)),q.sym(z_to_sz))
    q.sym(s_eq_z)
    assert q.eq(len(q.values)-1)==(h.Z,h.S)
    reverse=ConditionalProof(h.E(h.Z,h.S))
    reverse.congr(9,0,h.Z)
    assert reverse.eq(len(reverse.values)-1)==(h.Z,h.C(h.S,h.Z))
    return q,reverse

if __name__=='__main__':
    q,r=solve()
    result={'status':'PASS_CONDITIONAL_DERIVATIONS','old_target':29,'new_target':5,
            'forward_steps':len(q.steps)-1,'reverse_steps':len(r.steps)-1,
            'forward_assumption':q.values[0],'forward_conclusion':q.values[-1],
            'reverse_assumption':r.values[0],'reverse_conclusion':r.values[-1],
            'production_search_axioms_unchanged':True}
    Path(__file__).with_name('pra-iter12-target-equivalence.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,indent=2))
