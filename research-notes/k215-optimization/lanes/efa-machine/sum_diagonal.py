"""Bounded-sum diagonal arguments in the frozen20-schema system."""
from pathlib import Path
import json,sys
from sum_induction import Build
from sum_parameter import sum_congruence

HERE=Path(__file__).parent

class Diagonal(Build):
    def __init__(self):
        super().__init__()
        self.zero_left=self.import_facts(HERE/'sum-fragments.json',['addition_left_zero'])['addition_left_zero']
        a,b=self.C(self.L,self.R),self.C(self.R,self.R)
        self.assoc=self.induct(self.C(self.ADD,self.P(self.C(self.ADD,self.P(a,b)),self.L)),
            self.C(self.ADD,self.P(a,self.C(self.ADD,self.P(b,self.L)))),
            self.C(self.S,self.C(self.L,self.R)))
        f=self.C(self.ADD,self.P(self.R,self.L));g=self.C(self.ADD,self.P(self.L,self.R))
        w=self.C(self.S,self.C(self.L,self.R))
        ls=self.induct(self.C(self.ADD,self.P(self.C(self.S,self.R),self.L)),
            self.C(self.S,self.C(self.ADD,self.P(self.R,self.L))),w)
        self.left_succ=ls
        base=self.trans(self.prove(self.C(f,self.B),self.I),self.sym(self.zero_left))
        base=self.align(base,self.C(f,self.B),self.C(g,self.B))
        first=self.prove(self.C(f,self.T),self.C(w,self.D(f)))
        second=self.align(self.sym(self.inst(ls,self.P(self.R,self.L))),self.C(w,self.D(g)),self.C(g,self.T))
        self.commute=self.mp(self.mp(self.mp(self.ax(19,f,g,w),base),first),second)
    def plus(self,a,b):return self.cp(self.ADD,self.pp(a,b))
    def plus_eq(self,p,q):return self.canonical_eq(self.right(self.ADD,self.pair_cong(p,q)))
    def assoc_at(self,a,b,c):return self.inst(self.assoc,self.P(c,self.P(a,b)))
    def commute_at(self,a,b):return self.inst(self.commute,self.P(b,a))
    def align(self,proof,left,right):
        a,b=self.eq(proof)
        return self.trans(self.same(left,a),self.trans(proof,self.same(b,right)))
    def pull_sum(self,a,b,h):
        return self.import_facts(HERE/'sum-parameter-transport.json',['sum_parameter_transport'],
            {'initial':a,'summand':b,'parameter_map':h})['sum_parameter_transport']
    def zero_sum(self,a):
        return self.import_facts(HERE/'sum-parameter-transport.json',['sum_zero_summand'],
            {'initial':a})['sum_zero_summand']
    def mismatch(self,a,b):
        return self.C(self.ADD,self.P(self.C(self.SUB,self.P(a,b)),self.C(self.SUB,self.P(b,a))))
    def mismatch_cong(self,p,q):
        first=self.canonical_eq(self.right(self.SUB,self.pair_cong(p,q)))
        second=self.canonical_eq(self.right(self.SUB,self.pair_cong(q,p)))
        return self.plus_eq(first,second)
    def mismatch_zero(self,equality):
        a,b=self.eq(equality)
        diagonal=self.import_facts(HERE/'sum-fragments.json',['subtraction_diagonal'])['subtraction_diagonal']
        first=self.canonical_eq(self.right(self.SUB,self.pair_cong(self.refl(a),self.sym(equality))))
        first=self.trans(first,self.inst(diagonal,a))
        second=self.canonical_eq(self.right(self.SUB,self.pair_cong(self.refl(b),equality)))
        second=self.trans(second,self.inst(diagonal,b))
        result=self.plus_eq(first,second)
        return self.trans(result,self.prove(self.eq(result)[1],self.Z))
    def elementary_equal(self,a,b):
        def reduce(t):
            out=self.normalize(t);v=self.eq(out)[1];node=self.a.nodes[v]
            if node[0]=='C' and node[1]==self.ADD:
                pair=self.a.nodes[node[2]]
                if pair[0]=='P' and pair[1]==self.Z:
                    out=self.trans(out,self.inst(self.zero_left,pair[2]))
            return out
        left,right=reduce(a),reduce(b)
        assert self.eq(left)[1]==self.eq(right)[1]
        return self.trans(left,self.sym(right))
    def sum_head_shift(self,g):
        C,P,Z,R=self.C,self.P,self.Z,self.R
        u=self.SUM(Z,g);gt=self.cp(g,self.T);v=self.SUM(Z,gt)
        head=self.cp(g,self.cp(self.B,R))
        f=self.cp(u,self.T);h=self.plus(head,v)
        # Both base values equal g(0,x).
        fb=self.inst(self.ax(7,Z,g),self.B)
        fb=self.trans(fb,self.plus_eq(self.canonical_eq(self.ax(6,Z,g)),self.refl(self.cp(g,self.B))))
        fb=self.trans(fb,self.inst(self.zero_left,self.cp(g,self.B)))
        hb=self.plus_eq(self.refl(self.cp(g,self.B)),self.canonical_eq(self.ax(6,Z,gt)))
        hb=self.trans(hb,self.prove(self.eq(hb)[1],self.cp(g,self.B)))
        base=self.trans(fb,self.sym(hb))
        base=self.align(base,C(f,self.B),C(h,self.B))
        # Both successor values add g(n+1,x) to their old value.
        fs=self.inst(self.ax(7,Z,g),self.T)
        hs=self.plus_eq(self.refl(head),self.canonical_eq(self.ax(7,Z,gt)))
        hs=self.trans(hs,self.sym(self.assoc_at(head,v,gt)))
        erase=self.pp(self.L,self.cp(R,R))
        witness=self.plus(self.cp(self.L,R),self.cp(gt,erase))
        first=self.align(fs,C(f,self.T),C(witness,self.D(f)))
        second=self.align(self.sym(hs),C(witness,self.D(h)),C(h,self.T))
        proof=self.mp(self.mp(self.mp(self.ax(19,f,h,witness),base),first),second)
        return proof
    def zero_diagonal(self,f,left_zero,right_zero,joint):
        """Derived rule F(0,y)=F(x,0)=0 and F(Sx,Sy)=F(x,y) entail F=0."""
        C,P,Z,S,L,R=self.C,self.P,self.Z,self.S,self.L,self.R
        swap=self.pp(R,L);g=self.cp(f,swap);u=self.SUM(Z,g);row=self.cp(u,swap)
        both=self.pp(self.cp(S,L),self.cp(S,R))
        # A zero first argument makes the entire row sum zero.
        j0=P(L,C(Z,R));pull=self.pull_sum(Z,g,Z)
        body0=self.align(self.inst(left_zero,L),C(g,j0),Z)
        con=sum_congruence(self,self.prove(C(Z,Z),Z),body0)
        zero_row=self.trans(pull,self.trans(con,self.zero_sum(Z)))
        zero_row=self.trans(zero_row,self.prove(self.eq(zero_row)[1],Z))
        row_base=self.align(self.inst(zero_row,P(self.I,Z)),C(row,self.B),Z)
        # Shift both arguments of the row sum. Its new head is zero and the
        # shifted tail is the old row, by the supplied joint equation.
        gt=self.cp(g,self.T);v=self.SUM(Z,gt);js=P(L,C(S,R))
        pull_s=self.pull_sum(Z,gt,S)
        body_s=self.align(self.inst(joint,swap),C(gt,js),g)
        con=sum_congruence(self,self.prove(C(Z,S),Z),body_s)
        tail=self.trans(pull_s,con)
        tail=self.inst(tail,swap)
        head=self.inst(right_zero,C(S,L))
        shifted=self.inst(self.sum_head_shift(g),P(R,C(S,L)))
        shifted=self.trans(shifted,self.plus_eq(head,tail))
        shifted=self.trans(shifted,self.inst(self.zero_left,row))
        row_joint=self.align(shifted,C(row,both),row)
        change_b=self.pp(L,self.cp(S,R));change_a=self.T
        row_step=self.align(self.inst(self.ax(7,Z,g),swap),C(row,change_b),self.plus(row,f))
        relation=self.inst(row_step,change_a)
        relation=self.trans(self.sym(relation),self.canonical_eq(row_joint))
        # relation: row(Sa,b)+F(Sa,b)=row(a,b).
        gap=self.cp(f,change_a);history=self.SUM(Z,gap);total=self.plus(row,history)
        hb=self.canonical_eq(self.ax(6,Z,gap))
        tb=self.plus_eq(self.canonical_eq(row_base),hb)
        tb=self.trans(tb,self.prove(self.eq(tb)[1],Z))
        tb=self.align(tb,C(total,self.B),C(Z,self.B))
        hs=self.canonical_eq(self.ax(7,Z,gap));rt=self.cp(row,self.T)
        ts=self.plus_eq(self.refl(rt),hs)
        ts=self.trans(ts,self.plus_eq(self.refl(rt),self.commute_at(history,gap)))
        ts=self.trans(ts,self.sym(self.assoc_at(rt,gap,history)))
        ts=self.trans(ts,self.plus_eq(relation,self.refl(history)))
        keep=C(L,R)
        first=self.align(ts,C(total,self.T),C(keep,self.D(total)))
        second=self.prove(C(keep,self.D(Z)),C(Z,self.T))
        total_zero=self.mp(self.mp(self.mp(self.ax(19,total,Z,keep),tb),first),second)
        # Additive cancellation extracts row=0 from row+history=0.
        cancel=self.import_facts(HERE/'sum-subtraction-fragments.json',
            ['subtraction_add_cancel'])['subtraction_add_cancel']
        cancel=self.inst(cancel,P(history,row))
        to_zero=self.canonical_eq(self.right(self.SUB,self.pair_cong(total_zero,self.refl(history))))
        to_zero=self.trans(to_zero,self.prove(self.eq(to_zero)[1],Z))
        row_zero=self.trans(self.sym(cancel),to_zero)
        # The difference of consecutive zero row sums is F itself.
        lhs=self.inst(row_zero,change_b)
        rhs=self.plus_eq(row_zero,self.refl(f))
        rhs=self.trans(rhs,self.inst(self.zero_left,f))
        result=self.trans(self.sym(lhs),self.trans(self.canonical_eq(row_step),rhs))
        return self.align(self.sym(result),f,Z)

def main():
    p=Diagonal();g=p.V('summand')
    proof=p.sum_head_shift(g)
    C,P,L,R,Z,N=p.C,p.P,p.L,p.R,p.Z,p.N
    mode='recursion' if '--recursion' in sys.argv else 'decomposition' if '--decomposition' in sys.argv else 'comparison'
    both=P(C(p.S,L),C(p.S,R))
    if mode=='comparison':
        # Failure of comparison is stable under joint successor and zero on axes.
        f=C(N,C(p.ADD,P(C(N,C(p.SUB,P(L,R))),C(N,C(p.SUB,P(R,L))))))
        raw=p.normalize(C(f,p.B))
        turn=p.canonical_eq(p.right(N,p.commute_at(p.one,p.nn(p.I))))
        left=p.trans(raw,p.align(turn,p.eq(raw)[1],p.eq(turn)[1]))
        left=p.trans(left,p.prove(p.eq(left)[1],Z))
        right=p.prove(C(f,P(p.I,Z)),Z)
        joint=p.prove(C(f,both),f)
        claim='subtraction_comparability_zero'
        prefix='sum-diagonal-fragments'
    else:
        if mode=='recursion':
            pred=C(p.SUB,P(p.I,p.one))
            a=C(p.SUB,P(L,C(p.S,R)));b=C(pred,C(p.SUB,P(L,R)))
            claim='ordinary_recursion_zero_difference'
        else:
            a=C(p.ADD,P(L,C(p.SUB,P(R,L))))
            b=C(p.ADD,P(R,C(p.SUB,P(L,R))))
            claim='max_decomposition_zero_difference'
        f=p.mismatch(a,b)
        left=p.mismatch_zero(p.elementary_equal(C(a,p.B),C(b,p.B)))
        left=p.align(left,C(f,p.B),Z)
        axis=P(p.I,Z)
        right=p.mismatch_zero(p.elementary_equal(C(a,axis),C(b,axis)))
        right=p.align(right,C(f,axis),Z)
        if mode=='recursion':joint=p.prove(C(f,both),f)
        else:
            pa=p.inst(p.left_succ,P(C(p.SUB,P(R,L)),L))
            pb=p.inst(p.left_succ,P(C(p.SUB,P(L,R)),R))
            pa=p.trans(p.prove(C(a,both),p.eq(pa)[0]),pa)
            pb=p.trans(p.prove(C(b,both),p.eq(pb)[0]),pb)
            pa=p.align(pa,C(a,both),C(p.S,a))
            pb=p.align(pb,C(b,both),C(p.S,b))
            joint=p.mismatch_cong(pa,pb)
            joint=p.trans(joint,p.prove(p.eq(joint)[1],f))
            joint=p.align(joint,C(f,both),f)
        prefix='sum-'+mode+'-fragments'
    comparison=p.zero_diagonal(f,left,right,joint)
    cert={'format':'efa-sum-symbolic-AX-MP-v1','nodes':p.a.nodes,'proof':p.rows,
        'schemas':20,'extra_axioms':[],
        'conclusions':{'sum_head_shift':{'line':proof,'formula':p.values[proof]},
                       claim:{'line':comparison,'formula':p.values[comparison]}}}
    (HERE/(prefix+'.json')).write_text(json.dumps(cert,separators=(',',':'))+'\n')
    print(json.dumps({'nodes':len(p.a.nodes),'proof_lines':len(p.rows)}))

if __name__=='__main__':main()
