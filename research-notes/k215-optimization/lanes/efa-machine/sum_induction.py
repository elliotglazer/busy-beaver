"""Derive the internal bounded-induction schema in the frozen sum algebra.
The predicate is p=N o r for an arbitrary schematic elementary-function term r.
No bounded-induction or truth-table oracle is added to the proof calculus.
"""
from pathlib import Path
import json,gzip
from sum_boolean import BooleanProof

class Build(BooleanProof):
    def canonical(self,t):return self.eq(self.cart(t))[1]
    def cp(self,f,g):return self.canonical(self.C(f,g))
    def pp(self,f,g):return self.canonical(self.P(f,g))
    def nn(self,f):return self.cp(self.N,f)
    def aa(self,f,g):return self.cp(self.SUB,self.pp(f,self.nn(g)))
    def ii(self,f,g):return self.nn(self.cp(self.SUB,self.pp(f,g)))
    def canonical_eq(self,p):
        l,r=self.eq(p)
        return self.trans(self.sym(self.cart(l)),self.trans(p,self.cart(r)))
    def inst(self,p,arg):return self.canonical_eq(self.left(p,arg))
    def same(self,l,r):
        pl,pr=self.cart(l),self.cart(r)
        assert self.eq(pl)[1]==self.eq(pr)[1],('cartesian mismatch',self.a.nodes[self.eq(pl)[1]],self.a.nodes[self.eq(pr)[1]])
        return self.trans(pl,self.sym(pr))
    def liftN(self,p):return self.canonical_eq(self.right(self.N,p))
    def liftSub(self,p,q):return self.canonical_eq(self.right(self.SUB,self.pair_cong(p,q)))
    def liftAnd(self,p,q):return self.liftSub(p,self.liftN(q))
    def import_facts(self,path,names,substitutions=None):
        data=Path(path).read_bytes()
        if str(path).endswith('.gz'):data=gzip.decompress(data)
        cert=json.loads(data);old=cert['nodes'];rows=cert['proof']
        needed=set();todo=[cert['conclusions'][name]['line'] for name in names]
        while todo:
            i=todo.pop()
            if i in needed:continue
            needed.add(i)
            if rows[i][0]=='MP':todo.extend(rows[i][1:])
        nodemap={};proofmap={}
        def node(i):
            if i in nodemap:return nodemap[i]
            op,*args=old[i]
            if op=='parameter' and substitutions and args[0] in substitutions:
                out=substitutions[args[0]];nodemap[i]=out;return out
            out=self.a.put(op,*([node(x) for x in args] if op in ('C','P','SUM','E','Imp') else args))
            nodemap[i]=out;return out
        for i in sorted(needed):
            row=rows[i]
            if row[0]=='AX':j=self.ax(row[1],*(node(x) for x in row[2:]))
            else:j=self.mp(proofmap[row[1]],proofmap[row[2]])
            proofmap[i]=j
        out={}
        for name in names:
            claim=cert['conclusions'][name];out[name]=proofmap[claim['line']]
            assert self.values[out[name]]==node(claim['formula'])
        return out


def main():
    here=Path(__file__).parent;p=Build()
    old=p.import_facts(here/'sum-fragments.json',['zero_test_zero','subtraction_diagonal'])
    boolean=p.import_facts(here/'sum-boolean-fragments.json',['internal_induction_step_boolean'])
    C,P,Z,S,L,R,I=p.C,p.P,p.Z,p.S,p.L,p.R,p.I
    one=p.one;nt=p.N
    # N cubed = N and N(x) monus1 =0, using derived zero/successor cases.
    raw=p.truth_identity(p.neg(p.neg(p.boolean(0))),p.boolean(0),1)
    n3=p.inst(raw,P(I,Z))
    raw=p.truth_identity(C(p.SUB,P(p.boolean(0),one)),Z,1)
    n_bound=p.inst(raw,P(I,Z))
    # N(x+y)=And(N(x),N(y)), by Goodstein on the second addend.
    f=p.nn(p.cp(p.ADD,p.pp(R,L)));g=p.aa(p.nn(R),p.nn(L));w=Z
    base=p.prove(C(f,p.B),C(g,p.B))
    first=p.prove(C(f,p.T),C(w,p.D(f)))
    normalized=p.normalize(C(g,p.T))
    gstep=p.trans(normalized,p.inst(n_bound,R))
    second=p.trans(p.prove(C(w,p.D(g)),Z),p.sym(gstep))
    nadd_raw=p.mp(p.mp(p.mp(p.ax(19,f,g,w),base),first),second)
    nadd=p.inst(nadd_raw,P(R,L))
    # Arithmetic and Boolean helper facts are now proved without EFA induction.
    def stable(raw):return p.inst(n3,raw) # NN(N(raw))=N(raw)
    r=p.V('predicate_body');pred=p.nn(r)
    pred0=p.cp(pred,p.B);nextpred=p.cp(pred,p.T)
    initial=p.nn(pred0)
    implication=p.ii(pred,nextpred)
    badstep=p.nn(implication)
    history=p.SUM(initial,badstep)
    condition=p.nn(history)
    defect=p.aa(condition,p.nn(pred))
    # Initial accumulated defect: N(N(p0))=p0, hence p0 monus p0=0.
    hbase=p.canonical_eq(p.ax(6,initial,badstep))
    cbase=p.trans(p.liftN(hbase),stable(p.cp(r,p.B)))
    qbase=p.liftAnd(cbase,p.refl(p.nn(pred0)))
    # qB is And(CB,Not(p0)); expression rearrangement is cartesian only.
    qbase=p.trans(p.same(C(defect,p.B),p.eq(qbase)[0]),qbase)
    collapse=p.liftSub(p.refl(pred0),stable(p.cp(r,p.B)))
    qbase=p.trans(qbase,p.trans(collapse,p.inst(old['subtraction_diagonal'],pred0)))
    assert p.eq(qbase)==(C(defect,p.B),Z)
    # Condition step, using the SUM defining equation and the proved N-add law.
    hstep=p.canonical_eq(p.ax(7,initial,badstep))
    cstep=p.trans(p.liftN(hstep),p.inst(nadd,P(history,badstep)))
    # N(badstep)=NN(implication)=implication, since implication=N(raw).
    impraw=p.cp(p.SUB,p.pp(pred,nextpred))
    cstep=p.trans(cstep,p.liftAnd(p.refl(condition),stable(impraw)))
    qstep=p.liftAnd(cstep,p.refl(p.nn(nextpred)))
    qstep=p.trans(p.same(C(defect,p.T),p.eq(qstep)[0]),qstep)
    tuple3=P(history,P(r,P(p.cp(r,p.T),Z)))
    boolean_step=p.inst(boolean['internal_induction_step_boolean'],tuple3)
    qstep=p.trans(qstep,boolean_step)
    # Goodstein witness ignores the old defect except through And(v,Not(pnext)).
    erase=p.pp(L,p.cp(R,R));previous=p.cp(L,R)
    witness=p.aa(previous,p.nn(p.cp(nextpred,erase)))
    first=p.trans(qstep,p.same(p.eq(qstep)[1],C(witness,p.D(defect))))
    base=p.trans(qbase,p.sym(p.ax(2,p.B)))
    second=p.prove(C(witness,p.D(Z)),C(Z,p.T))
    defect_zero=p.mp(p.mp(p.mp(p.ax(19,defect,Z,witness),base),first),second)
    # Imp(condition,p)=N(condition monus p)=1.
    q_to_sub=p.liftSub(p.refl(condition),stable(r))
    raw_zero=p.trans(p.sym(q_to_sub),defect_zero)
    induction=p.trans(p.liftN(raw_zero),p.canonical_eq(old['zero_test_zero']))
    goal=p.E(p.ii(condition,pred),one)
    assert p.values[induction]==goal
    cert={'format':'efa-sum-symbolic-AX-MP-v1','nodes':p.a.nodes,'proof':p.rows,
      'conclusions':{'internal_bounded_induction':{'line':induction,'formula':goal}},
      'schemas':20,'extra_axioms':[],
      'definition_nodes':{'predicate_body':r,'predicate':pred,'initial_bad':initial,
                          'step_bad':badstep,'history':history,'condition':condition,
                          'defect':defect,'witness':witness},
      'scope':'Derived universal bounded-induction axiom for any predicate N o r; no added induction axiom'}
    (here/'sum-internal-induction.json').write_text(json.dumps(cert,separators=(',',':'))+'\n')
    print(json.dumps({'nodes':len(p.a.nodes),'proof_lines':len(p.rows),'endpoint':'internal_bounded_induction'}))

if __name__=='__main__':main()
