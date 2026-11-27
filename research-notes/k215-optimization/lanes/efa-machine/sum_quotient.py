"""Consume the quotient relation's diagonal lemmas in arithmetic transport."""
import json,gzip
from sum_equivalence import Equality,HERE
from sum_parameter import sum_congruence


class Quotient(Equality):
    def __init__(self):
        super().__init__()
        self.shift=self.import_facts(HERE/'sum-subtraction-fragments.json',
            ['subtraction_shift'])['subtraction_shift']
        self.mul=self.SUM(self.Z,self.R)
        self.relation_transitivity=None
    def product(self,a,b):return self.cp(self.mul,self.pp(a,b))
    def add_invariant(self,a,b,c):
        first=self.inst(self.shift,self.P(c,self.P(a,b)))
        second=self.inst(self.shift,self.P(c,self.P(b,a)))
        result=self.liftN(self.plus_eq(first,second))
        return self.align(result,self.eqfn(self.plus(a,c),self.plus(b,c)),self.eqfn(a,b))
    def zero_pair_parameter(self,f,face0,face1,joint):
        """Two-coordinate diagonal rule with a third coordinate left arbitrary."""
        row=self.cs(1,f)
        base=self.cs_axis_zero(1,f,0,face0)
        base=self.align(self.inst(base,self.B),self.C(row,self.B),self.Z)
        shifted=self.inst(self.head_cs(1,f),self.incs[0])
        head=self.inst(face1,self.incs[0])
        commute=self.commute_cs(1,self.cp(f,self.incs[1]),self.incs[0])
        tail=self.trans(self.canonical_eq(commute),self.lift_cs(1,self.canonical_eq(joint)))
        shifted=self.trans(shifted,self.plus_eq(head,tail))
        shifted=self.trans(shifted,self.inst(self.zero_left,row))
        expansion=self.inst(self.step_cs(1,f),self.incs[0])
        relation=self.trans(self.sym(expansion),self.canonical_eq(shifted))
        result=self.decreasing_zero(row,self.cp(f,self.incs[0]),base,relation)
        return self.unsum(1,f,result)
    def multiplication_one_argument(self):
        a,b,c=self.coords
        x,y=self.product(a,c),self.product(b,c)
        f=self.cp(self.SUB,self.pp(self.eqfn(a,b),self.eqfn(x,y)))
        faces=[self.finite_zero(self.cp(f,self.zeros[i]),[1-i]) for i in range(2)]
        faces=[self.align(proof,self.C(f,self.zeros[i]),self.Z) for i,proof in enumerate(faces)]
        both=self.pack3([self.cp(self.S,a),self.cp(self.S,b),c])
        # SUM's defining step adds the common multiplier to both products.
        px=self.inst(self.ax(7,self.Z,self.R),self.P(a,c))
        py=self.inst(self.ax(7,self.Z,self.R),self.P(b,c))
        eqproducts=self.liftN(self.mismatch_cong(px,py))
        eqproducts=self.trans(eqproducts,self.add_invariant(x,y,c))
        eqproducts=self.align(eqproducts,self.C(self.eqfn(x,y),both),self.eqfn(x,y))
        eqinputs=self.prove(self.C(self.eqfn(a,b),both),self.eqfn(a,b))
        joint=self.liftSub(eqinputs,eqproducts)
        joint=self.align(joint,self.C(f,both),f)
        return self.zero_pair_parameter(f,faces[0],faces[1],joint)
    def multiplication_commutative(self):
        l,r=self.L,self.R
        m=self.product(l,r)
        f=self.product(l,self.cp(self.S,r));g=self.plus(m,l)
        # Incrementing the second factor adds the first factor.
        fb=self.inst(self.ax(6,self.Z,r),self.S)
        gb=self.plus_eq(self.canonical_eq(self.ax(6,self.Z,r)),self.refl(self.Z))
        gb=self.trans(gb,self.prove(self.eq(gb)[1],self.Z))
        base=self.align(self.trans(fb,self.sym(gb)),self.C(f,self.B),self.C(g,self.B))
        erase=self.pp(l,self.cp(r,r));previous=self.cp(l,r)
        witness=self.plus(previous,self.cp(self.cp(self.S,r),erase))
        first=self.align(self.inst(self.ax(7,self.Z,r),self.P(l,self.cp(self.S,r))),self.C(f,self.T),self.C(witness,self.D(f)))
        gs=self.plus_eq(self.canonical_eq(self.ax(7,self.Z,r)),self.refl(self.cp(self.S,l)))
        gs=self.align(gs,self.C(g,self.T),self.eq(gs)[1])
        gs=self.trans(gs,self.normalize(self.eq(gs)[1]))
        middle=self.assoc_at(m,r,l)
        middle=self.trans(middle,self.plus_eq(self.refl(m),self.commute_at(r,l)))
        middle=self.trans(middle,self.sym(self.assoc_at(m,l,r)))
        gs=self.trans(gs,self.canonical_eq(self.right(self.S,middle)))
        second=self.trans(self.prove(self.C(witness,self.D(g)),self.eq(gs)[1]),self.sym(gs))
        right_step=self.mp(self.mp(self.mp(self.ax(19,f,g,witness),base),first),second)
        # The transpose now has the same zero and successor equations.
        f=m;g=self.product(r,l)
        zero=self.pull_sum(self.Z,r,self.Z)
        initial=self.C(self.Z,self.Z);body=self.C(r,self.P(l,self.C(self.Z,r)))
        zero=self.trans(zero,sum_congruence(self,self.prove(initial,self.Z),self.prove(body,self.Z)))
        zero=self.trans(zero,self.zero_sum(self.Z))
        zero=self.trans(zero,self.prove(self.eq(zero)[1],self.Z))
        zero=self.inst(zero,self.P(self.I,self.Z))
        gb=self.align(zero,self.C(g,self.B),self.Z)
        base=self.trans(self.ax(6,self.Z,r),self.sym(gb))
        witness=self.plus(previous,self.cp(r,erase))
        first=self.align(self.ax(7,self.Z,r),self.C(f,self.T),self.C(witness,self.D(f)))
        gs=self.inst(right_step,self.P(r,l))
        second=self.align(self.sym(gs),self.C(witness,self.D(g)),self.C(g,self.T))
        return self.mp(self.mp(self.mp(self.ax(19,f,g,witness),base),first),second)
    def addition_two_arguments(self):
        trans=self.import_facts(HERE/'sum-equality-transitivity.json.gz',
            ['equality_transitivity'])['equality_transitivity']
        self.relation_transitivity=trans
        a,b,c,d=self.L,self.cp(self.L,self.R),self.cp(self.L,self.cp(self.R,self.R)),self.cp(self.R,self.cp(self.R,self.R))
        x,y,z=self.plus(a,c),self.plus(b,c),self.plus(b,d)
        result=self.inst(trans,self.pack3([x,y,z]))
        first=self.add_invariant(a,b,c)
        turn=self.liftN(self.mismatch_cong(self.commute_at(b,c),self.commute_at(b,d)))
        second=self.trans(turn,self.add_invariant(c,d,b))
        changed=self.liftAnd(first,self.liftAnd(second,self.refl(self.nn(self.eqfn(x,z)))))
        return self.trans(self.sym(changed),result)
    def relation_from_difference(self,proof,a,b):
        proof=self.align(proof,self.mismatch(a,b),self.Z)
        out=self.liftN(proof)
        out=self.trans(out,self.prove(self.eq(out)[1],self.one))
        return self.align(out,self.eqfn(a,b),self.one)
    def relation_from_guard(self,guard,premise,a,b):
        """Given P=1 and P-E(a,b)=0, construct E(a,b)=1."""
        q=self.eqfn(a,b)
        change=self.liftSub(premise,self.refl(q))
        change=self.trans(change,self.same(self.eq(change)[1],self.nn(q)))
        not_zero=self.trans(self.sym(change),self.canonical_eq(guard))
        twice=self.liftN(not_zero)
        twice=self.trans(twice,self.prove(self.eq(twice)[1],self.one))
        stable=self.inst(self.boolean_n3,self.mismatch(a,b))
        return self.trans(self.sym(stable),twice)
    def relation_chain(self,first,second,a,b,c):
        proof=self.inst(self.relation_transitivity,self.pack3([a,b,c]))
        change=self.liftAnd(first,self.liftAnd(second,self.refl(self.nn(self.eqfn(a,c)))))
        change=self.trans(change,self.prove(self.eq(change)[1],self.nn(self.eqfn(a,c))))
        not_zero=self.trans(self.sym(change),proof)
        twice=self.liftN(not_zero)
        twice=self.trans(twice,self.prove(self.eq(twice)[1],self.one))
        stable=self.inst(self.boolean_n3,self.mismatch(a,c))
        return self.trans(self.sym(stable),twice)
    def product_transport(self,first,second,a,b,c,d,common,commutative):
        guard=self.inst(common,self.pack3([a,b,c]))
        left=self.relation_from_guard(guard,first,self.product(a,c),self.product(b,c))
        guard=self.inst(common,self.pack3([c,d,b]))
        right=self.relation_from_guard(guard,second,self.product(c,b),self.product(d,b))
        switch=self.liftN(self.mismatch_cong(self.inst(commutative,self.P(b,c)),self.inst(commutative,self.P(b,d))))
        right=self.trans(switch,right)
        return self.relation_chain(left,right,self.product(a,c),self.product(b,c),self.product(b,d))
    def consumed_transport(self,common,commutative):
        """Apply binary quotient substitution to two earlier zero-diagonal outputs."""
        a,b,c,d=self.L,self.cp(self.L,self.R),self.cp(self.L,self.cp(self.R,self.R)),self.cp(self.R,self.cp(self.R,self.R))
        pred=self.cp(self.SUB,self.pp(self.I,self.one))
        u=self.cp(self.SUB,self.pp(a,self.cp(self.S,b)))
        v=self.cp(pred,self.cp(self.SUB,self.pp(a,b)))
        x=self.plus(c,self.cp(self.SUB,self.pp(d,c)))
        y=self.plus(d,self.cp(self.SUB,self.pp(c,d)))
        rec=self.import_facts(HERE/'sum-recursion-fragments.json',['ordinary_recursion_zero_difference'])['ordinary_recursion_zero_difference']
        dec=self.import_facts(HERE/'sum-decomposition-fragments.json',['max_decomposition_zero_difference'])['max_decomposition_zero_difference']
        first=self.relation_from_difference(self.inst(rec,self.P(a,b)),u,v)
        second=self.relation_from_difference(self.inst(dec,self.P(c,d)),x,y)
        return self.product_transport(first,second,u,v,x,y,common,commutative)
    def basic_facts(self):
        a,b,c=self.coords
        reflexivity=self.prove(self.eqfn(self.I,self.I),self.one)
        symmetry=self.liftN(self.commute_at(self.cp(self.SUB,self.pp(a,b)),self.cp(self.SUB,self.pp(b,a))))
        symmetry=self.align(symmetry,self.eqfn(a,b),self.eqfn(b,a))
        successor=self.prove(self.eqfn(self.cp(self.S,a),self.cp(self.S,b)),self.eqfn(a,b))
        addition=self.add_invariant(a,b,c)
        multiplication=self.multiplication_one_argument()
        commute=self.multiplication_commutative()
        addition2=self.addition_two_arguments()
        transport=self.consumed_transport(multiplication,commute)
        return {'equality_reflexivity':reflexivity,'equality_symmetry':symmetry,
            'equality_successor':successor,'equality_addition_common':addition,
            'equality_multiplication_common':multiplication,
            'multiplication_commutative':commute,'equality_addition_binary':addition2,
            'zero_diagonal_product_transport':transport}


def save(p,facts,prefix,max_bytes=16000000):
    live=set();todo=list(facts.values())
    while todo:
        i=todo.pop()
        if i in live:continue
        live.add(i)
        if p.rows[i][0]=='MP':todo.extend(p.rows[i][1:])
    keep=set();todo=[p.Z,p.S,p.L,p.R,p.ADD,p.SUB,p.EXP,p.I,p.B,p.T,p.one,p.N]
    for i in live:
        todo.append(p.values[i])
        if p.rows[i][0]=='AX':todo.extend(p.rows[i][2:])
    while todo:
        i=todo.pop()
        if i in keep:continue
        keep.add(i);op,*xs=p.a.nodes[i]
        if op in ('C','P','SUM','E','Imp'):todo.extend(xs)
    nm={x:i for i,x in enumerate(sorted(keep))};rm={x:i for i,x in enumerate(sorted(live))}
    nodes=[];rows=[]
    for i in sorted(keep):
        op,*xs=p.a.nodes[i]
        nodes.append([op,*([nm[x] for x in xs] if op in ('C','P','SUM','E','Imp') else xs)])
    for i in sorted(live):
        row=p.rows[i]
        rows.append(['AX',row[1],*(nm[x] for x in row[2:])] if row[0]=='AX' else ['MP',rm[row[1]],rm[row[2]]])
    cert={'format':'efa-sum-symbolic-AX-MP-v1','nodes':nodes,'proof':rows,'schemas':20,'extra_axioms':[],
        'conclusions':{k:{'line':rm[v],'formula':nm[p.values[v]]} for k,v in facts.items()}}
    raw=(json.dumps(cert,separators=(',',':'))+'\n').encode('ascii');assert len(raw)<max_bytes
    compressed=gzip.compress(raw,mtime=0)
    (HERE/(prefix+'.json.gz')).write_bytes(compressed)
    print({'nodes':len(nodes),'proof_lines':len(rows),'json_bytes':len(raw),'stored_bytes':len(compressed)})


def main():
    p=Quotient();facts=p.basic_facts()
    # Exact literal endpoints, independent of the internal Cartesian reducer.
    a,b,c=p.coords
    eq=lambda x,y:p.C(p.N,p.mismatch(x,y))
    add=lambda x,y:p.C(p.ADD,p.P(x,y))
    mul=lambda x,y:p.C(p.mul,p.P(x,y))
    targets={'equality_reflexivity':(eq(p.I,p.I),p.one),
        'equality_symmetry':(eq(a,b),eq(b,a)),
        'equality_successor':(eq(p.C(p.S,a),p.C(p.S,b)),eq(a,b)),
        'equality_addition_common':(eq(add(a,c),add(b,c)),eq(a,b)),
        'equality_multiplication_common':(p.C(p.SUB,p.P(eq(a,b),eq(mul(a,c),mul(b,c)))),p.Z)}
    targets['multiplication_commutative']=(mul(p.L,p.R),mul(p.R,p.L))
    a,b,c,d=p.L,p.C(p.L,p.R),p.C(p.L,p.C(p.R,p.R)),p.C(p.R,p.C(p.R,p.R))
    conjunction=lambda x,y:p.C(p.SUB,p.P(x,p.C(p.N,y)))
    targets['equality_addition_binary']=(conjunction(eq(a,b),conjunction(eq(c,d),p.C(p.N,eq(add(a,c),add(b,d))))),p.Z)
    minus=lambda x,y:p.C(p.SUB,p.P(x,y))
    pred=p.C(p.SUB,p.P(p.I,p.one))
    u=minus(a,p.C(p.S,b));v=p.C(pred,minus(a,b))
    x=add(c,minus(d,c));y=add(d,minus(c,d))
    targets['zero_diagonal_product_transport']=(eq(mul(u,x),mul(v,y)),p.one)
    facts={k:p.align(v,*targets[k]) for k,v in facts.items()}
    save(p,facts,'sum-quotient-arithmetic')

if __name__=='__main__':main()
