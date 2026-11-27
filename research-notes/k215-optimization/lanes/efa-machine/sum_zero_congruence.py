"""Guarded zero-test congruence for the arithmetic equality interpretation."""
from pathlib import Path
import json
from sum_induction import Build


def main():
    p=Build();C,P,N,D,A,L,R,Z=p.C,p.P,p.N,p.SUB,p.ADD,p.L,p.R,p.Z
    def delta(a,b):return C(A,P(C(D,P(a,b)),C(D,P(b,a))))
    f=C(D,P(C(N,delta(L,R)),C(N,delta(C(N,L),C(N,R)))))
    bound=p.truth_identity(C(D,P(p.boolean(0),p.one)),Z,1)
    bound=p.inst(bound,P(p.I,Z))
    def align(proof,left,right):
        a,b=p.eq(proof)
        return p.trans(p.same(left,a),p.trans(proof,p.same(b,right)))
    def zero(proof,left):return align(proof,left,C(Z,p.B))
    # First input zero: split the second input into zero and successor.
    base_function=C(C(f,p.B),L)
    base0=align(p.prove(C(base_function,p.B),Z),C(base_function,p.B),C(Z,p.B))
    bases=align(p.prove(C(base_function,p.T),Z),C(base_function,p.T),C(Z,p.T))
    base=p.cases(base_function,Z,base0,bases)
    base=p.inst(base,P(p.I,Z))
    base=align(base,C(f,p.B),C(Z,p.B))
    # First input a successor: split the second input as well.
    swap=P(R,L);step_function=C(C(f,p.T),swap)
    step0=align(p.prove(C(step_function,p.B),Z),C(step_function,p.B),C(Z,p.B))
    steps=p.normalize(C(step_function,p.T))
    limit=p.inst(bound,delta(R,L))
    steps=p.trans(steps,p.same(p.eq(steps)[1],p.eq(limit)[0]))
    steps=p.trans(steps,limit)
    steps=align(steps,C(step_function,p.T),C(Z,p.T))
    step=p.cases(step_function,Z,step0,steps)
    step=p.inst(step,swap)
    step=align(step,C(f,p.T),C(Z,p.T))
    result=p.cases(f,Z,base,step)
    cert={'format':'efa-sum-symbolic-AX-MP-v1','nodes':p.a.nodes,'proof':p.rows,
        'schemas':20,'extra_axioms':[],
        'conclusions':{'zero_test_congruence':{'line':result,'formula':p.values[result]}}}
    here=Path(__file__).parent
    (here/'sum-zero-congruence.json').write_text(json.dumps(cert,separators=(',',':'))+'\n')
    print(json.dumps({'nodes':len(p.a.nodes),'proof_lines':len(p.rows)}))

if __name__=='__main__':main()
