"""Three-coordinate bounded-sum proof operations, expanded to frozen AX/MP."""
from sum_diagonal import Diagonal,HERE
from sum_parameter import sum_congruence

class Box(Diagonal):
    def __init__(self):
        super().__init__()
        self.coords=[self.L,self.cp(self.L,self.R),self.cp(self.R,self.R)]
        self.updates=[self.set_coord(i,self.L,self.R) for i in range(3)]
        self.evals=[self.pp(x,self.I) for x in self.coords]
        self.incs=[self.set_coord(i,self.cp(self.S,self.coords[i])) for i in range(3)]
        self.zeros=[self.set_coord(i,self.Z) for i in range(3)]
    def pack3(self,xs):return self.pp(xs[0],self.pp(xs[1],xs[2]))
    def set_coord(self,i,value,env=None):
        env=self.I if env is None else env
        return self.pack3([value if j==i else self.cp(x,env) for j,x in enumerate(self.coords)])
    def cs(self,i,f):
        return self.cp(self.SUM(self.Z,self.cp(f,self.updates[i])),self.evals[i])
    def lift_cs(self,i,equality):
        a,b=self.eq(equality)
        body=self.canonical_eq(self.left(equality,self.updates[i]))
        con=sum_congruence(self,self.refl(self.Z),body)
        return self.align(self.inst(con,self.evals[i]),self.cs(i,a),self.cs(i,b))
    def commute_cs(self,i,f,h):
        """h preserves coordinate i and commutes with overwriting that coordinate."""
        g=self.cp(f,self.updates[i]);jh=self.P(self.L,self.C(h,self.R))
        pull=self.pull_sum(self.Z,g,h)
        body=self.same(self.C(g,jh),self.cp(self.cp(f,h),self.updates[i]))
        con=sum_congruence(self,self.prove(self.C(self.Z,h),self.Z),body)
        result=self.inst(self.trans(pull,con),self.evals[i])
        return self.align(result,self.C(self.cs(i,f),h),self.cs(i,self.cp(f,h)))
    def erase_parameter(self,i,f,h):
        """Change the overwritten coordinate of the original environment only."""
        g=self.cp(f,self.updates[i]);jh=self.P(self.L,self.C(h,self.R))
        pull=self.pull_sum(self.Z,g,h)
        body=self.same(self.C(g,jh),g)
        con=sum_congruence(self,self.prove(self.C(self.Z,h),self.Z),body)
        return self.trans(pull,con)
    def step_cs(self,i,f):
        g=self.cp(f,self.updates[i]);bound=self.cp(self.S,self.coords[i])
        erase=self.inst(self.erase_parameter(i,f,self.incs[i]),self.pp(bound,self.I))
        step=self.inst(self.ax(7,self.Z,g),self.evals[i])
        result=self.trans(erase,step)
        return self.align(result,self.C(self.cs(i,f),self.incs[i]),self.plus(self.cs(i,f),f))
    def head_cs(self,i,f):
        g=self.cp(f,self.updates[i]);gt=self.cp(g,self.T)
        bound=self.cp(self.S,self.coords[i])
        erase=self.inst(self.erase_parameter(i,f,self.incs[i]),self.pp(bound,self.I))
        head=self.inst(self.sum_head_shift(g),self.evals[i])
        body=self.same(gt,self.cp(self.cp(f,self.incs[i]),self.updates[i]))
        tail=self.inst(sum_congruence(self,self.refl(self.Z),body),self.evals[i])
        finish=self.plus_eq(self.refl(self.cp(f,self.zeros[i])),tail)
        result=self.trans(erase,self.trans(head,finish))
        return self.align(result,self.C(self.cs(i,f),self.incs[i]),
            self.plus(self.cp(f,self.zeros[i]),self.cs(i,self.cp(f,self.incs[i]))))
    def cs_zero(self,i):
        g=self.cp(self.Z,self.updates[i]);assert g==self.Z
        zero=self.zero_sum(self.Z)
        return self.align(self.inst(zero,self.evals[i]),self.cs(i,self.Z),self.Z)
    def sum_zero_proof(self,i,equality):
        assert self.eq(equality)[1]==self.Z
        return self.trans(self.lift_cs(i,equality),self.cs_zero(i))
    def cs_axis_zero(self,i,f,j,axis):
        assert i!=j
        result=self.commute_cs(i,f,self.zeros[j])
        result=self.trans(result,self.sum_zero_proof(i,self.canonical_eq(axis)))
        return self.align(result,self.C(self.cs(i,f),self.zeros[j]),self.Z)
    def shuffle(self,a,b,c,d):
        result=self.assoc_at(a,b,self.plus(c,d))
        result=self.trans(result,self.plus_eq(self.refl(a),self.sym(self.assoc_at(b,c,d))))
        middle=self.plus_eq(self.commute_at(b,c),self.refl(d))
        result=self.trans(result,self.plus_eq(self.refl(a),middle))
        result=self.trans(result,self.plus_eq(self.refl(a),self.assoc_at(c,b,d)))
        return self.trans(result,self.sym(self.assoc_at(a,c,self.plus(b,d))))
    def linear_sum(self,g,h):
        u=self.SUM(self.Z,g);v=self.SUM(self.Z,h)
        f=self.SUM(self.Z,self.plus(g,h));q=self.plus(u,v)
        fb=self.canonical_eq(self.ax(6,self.Z,self.plus(g,h)))
        qb=self.plus_eq(self.canonical_eq(self.ax(6,self.Z,g)),self.canonical_eq(self.ax(6,self.Z,h)))
        qb=self.trans(qb,self.prove(self.eq(qb)[1],self.Z))
        base=self.align(self.trans(fb,self.sym(qb)),self.C(f,self.B),self.C(q,self.B))
        fs=self.canonical_eq(self.ax(7,self.Z,self.plus(g,h)))
        qs=self.plus_eq(self.canonical_eq(self.ax(7,self.Z,g)),self.canonical_eq(self.ax(7,self.Z,h)))
        qs=self.trans(qs,self.shuffle(u,g,v,h))
        erase=self.pp(self.L,self.cp(self.R,self.R))
        w=self.plus(self.cp(self.L,self.R),self.cp(self.plus(g,h),erase))
        first=self.align(fs,self.C(f,self.T),self.C(w,self.D(f)))
        second=self.align(self.sym(qs),self.C(w,self.D(q)),self.C(q,self.T))
        return self.mp(self.mp(self.mp(self.ax(19,f,q,w),base),first),second)
    def linear_cs(self,i,f,g):
        a,b=self.cp(f,self.updates[i]),self.cp(g,self.updates[i])
        linear=self.inst(self.linear_sum(a,b),self.evals[i])
        # Canonical composition distributes over the pointwise addition.
        assert self.cp(self.plus(f,g),self.updates[i])==self.plus(a,b)
        return self.align(linear,self.cs(i,self.plus(f,g)),self.plus(self.cs(i,f),self.cs(i,g)))
    def box(self,f,indices):
        return f if not indices else self.cs(indices[0],self.box(f,indices[1:]))
    def box_axis(self,f,indices,i,axis):
        if not indices:return axis
        j,*tail=indices;q=self.box(f,tail)
        return self.cs_axis_zero(j,q,i,self.box_axis(f,tail,i,axis))
    def box_shift(self,f,indices,faces,joint):
        if not indices:return joint
        i,*tail=indices;q=self.box(f,tail)
        all_inc=self.pack3([self.cp(self.S,x) for x in self.coords])
        other=self.pack3([x if j==i else self.cp(self.S,x) for j,x in enumerate(self.coords)])
        head=self.inst(self.head_cs(i,q),other)
        axis=self.inst(self.box_axis(f,tail,i,faces[i]),other)
        commute=self.commute_cs(i,self.cp(q,self.incs[i]),other)
        head=self.trans(head,self.plus_eq(axis,self.canonical_eq(commute)))
        shifted=self.box_shift(f,tail,faces,joint)
        tailproof=self.lift_cs(i,self.canonical_eq(shifted))
        head=self.trans(head,self.plus_eq(self.refl(self.Z),tailproof))
        head=self.trans(head,self.inst(self.zero_left,self.cs(i,q)))
        return self.align(head,self.C(self.cs(i,q),all_inc),self.cs(i,q))
    def decreasing_zero(self,f,gap,base,relation):
        """From f(0)=0 and f(Sn)+gap(n)=f(n), derive f=0."""
        history=self.SUM(self.Z,gap);total=self.plus(f,history)
        hb=self.canonical_eq(self.ax(6,self.Z,gap))
        tb=self.plus_eq(self.canonical_eq(base),hb)
        tb=self.trans(tb,self.prove(self.eq(tb)[1],self.Z))
        tb=self.align(tb,self.C(total,self.B),self.C(self.Z,self.B))
        hs=self.canonical_eq(self.ax(7,self.Z,gap));ft=self.cp(f,self.T)
        ts=self.plus_eq(self.refl(ft),hs)
        ts=self.trans(ts,self.plus_eq(self.refl(ft),self.commute_at(history,gap)))
        ts=self.trans(ts,self.sym(self.assoc_at(ft,gap,history)))
        ts=self.trans(ts,self.plus_eq(relation,self.refl(history)))
        keep=self.C(self.L,self.R)
        first=self.align(ts,self.C(total,self.T),self.C(keep,self.D(total)))
        second=self.prove(self.C(keep,self.D(self.Z)),self.C(self.Z,self.T))
        total_zero=self.mp(self.mp(self.mp(self.ax(19,total,self.Z,keep),tb),first),second)
        cancel=self.import_facts(HERE/'sum-subtraction-fragments.json',
            ['subtraction_add_cancel'])['subtraction_add_cancel']
        cancel=self.inst(cancel,self.P(history,f))
        out=self.canonical_eq(self.right(self.SUB,self.pair_cong(total_zero,self.refl(history))))
        out=self.trans(out,self.prove(self.eq(out)[1],self.Z))
        return self.align(self.trans(self.sym(cancel),out),f,self.Z)
    def unsum(self,i,f,proof):
        lhs=self.inst(proof,self.incs[i])
        rhs=self.plus_eq(proof,self.refl(f))
        rhs=self.trans(rhs,self.inst(self.zero_left,f))
        out=self.trans(self.sym(lhs),self.trans(self.canonical_eq(self.step_cs(i,f)),rhs))
        return self.align(self.sym(out),f,self.Z)
    def zero_triple(self,f,faces,joint):
        """Zero on three faces and invariant under simultaneous successor."""
        q=self.cs(2,f);box=self.cs(1,q)
        base=self.box_axis(f,[1,2],0,faces[0])
        base=self.align(self.inst(base,self.B),self.C(box,self.B),self.Z)
        shifted=self.box_shift(f,[1,2],faces,joint)
        first=self.step_cs(1,q)
        second=self.commute_cs(1,q,self.incs[2])
        second=self.trans(second,self.lift_cs(1,self.canonical_eq(self.step_cs(2,f))))
        second=self.trans(second,self.linear_cs(1,q,f))
        d1=q;d2=self.cs(1,f)
        expansion=self.inst(first,self.incs[2])
        expansion=self.trans(expansion,self.plus_eq(self.canonical_eq(second),self.refl(self.cp(d1,self.incs[2]))))
        expansion=self.trans(expansion,self.assoc_at(box,d2,self.cp(d1,self.incs[2])))
        gapbase=self.plus(d2,self.cp(d1,self.incs[2]))
        expansion=self.inst(expansion,self.incs[0])
        relation=self.trans(self.sym(expansion),self.canonical_eq(shifted))
        gap=self.cp(gapbase,self.incs[0])
        zero_box=self.decreasing_zero(box,gap,base,relation)
        return self.unsum(2,f,self.unsum(1,q,zero_box))

def main():
    p=Box();f=p.V('function');g=p.V('other')
    for i in range(3):
        p.step_cs(i,f);p.head_cs(i,f);p.linear_cs(i,f,g)
        j=(i+1)%3;p.commute_cs(i,f,p.incs[j])
    print({'nodes':len(p.a.nodes),'proof_lines':len(p.rows)})

if __name__=='__main__':main()
