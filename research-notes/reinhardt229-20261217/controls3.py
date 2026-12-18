"""Finite controls for the 229-state, three-command ZFR table.

Add the pinned R287 folder to sys.path before import.

Adapted from maxilism's CC BY 4.0 R287 proof compiler and R273 controls.
Call commands3(table, dag, old, perm, preboot=None) with the new literal table,
new logical DAG, original R287 DAG, physical permutation and optional intermediate
table. Call proof_words(gates, shift, spec=spec) with the symbolic gates. Each
row of spec is (name, ignored_search_index, number_of_prior_groups_to_pop).
Provide the nine symbolic gates including hull = N(CoreQ). If spec is absent
the verifier selects the published grouping of these nine gates.
The open hypotheses used only by symbolic tests are never added to the table.
"""
from hashlib import sha256
from functools import lru_cache
from collections import Counter, namedtuple
import calculus_rdc_v8 as C
import hilbert_smoke_compiler as hp
from cdag_vm import build_canonical_frame
if not __debug__:
    raise RuntimeError('Assertions are required')
I,Q,E,J,M,N,P,O,A=C.sI,C.sQ,C.sE,C.sJ,C.sM,C.sNeg,C.sP,C.sInt,C.sAdd1
pair=C.cPair
def pack(commands):
    # (0,) shift; (1,x) MP; (2,a,x,y,fallthrough) main.
    # A failed comparison a=d+x consumes a further raw zero in these words.
    p=0
    for cmd in reversed(commands):
        if cmd[0]==0:
            assert len(cmd)==1
            tag=0
        elif cmd[0]==1:
            tag=1
            p=pair(cmd[1],p)
        else:
            assert cmd[0]==2
            _,a,x,y,fall=cmd
            if fall:p=pair(0,p)
            tag=a+2
            p=pair(y,pair(x,p))
        p=1+pair(tag,p)
    return p

def literal_positive(table,dag,perm):
    prog=dag.to_rm_prog(inline_clr=True)
    def run(cmd,logical):
        logical=list(logical)+[pack(cmd)]
        width=40;pc=21;q=36;head=0;total=0
        def frame():
            regs=[0]*9
            for i,j in enumerate(perm):regs[j]=logical[i]
            return build_canonical_frame(dag.sites()[pc][0],regs,width,0)
        ones=frame()
        for step in range(1,2001):
            op=prog[pc]
            for _ in range(15000):
                total+=1
                tr=table[q][int(head in ones)]
                if tr is None:
                    assert op.kind=='HALT' and pc==10 and (q,int(head in ones))==(44,0)
                    print('literal supplied frame',cmd,'pl',pack(cmd),'TM',total,'RM',step,flush=True)
                    return total,step
                w,delta,q=tr
                (ones.add if w else ones.discard)(head)
                head+=delta
                if (q,head)==(36,0):break
            else:raise AssertionError('instruction exceeded budget')
            pc=op.nxt
            if op.kind=='INC':
                logical[op.reg]+=1;width+=1
            elif op.kind=='DEC':
                if logical[op.reg]:logical[op.reg]-=1;width+=1
                else:pc=op.zero
            else:assert op.kind=='JMP'
            assert ones==frame(),(step,op,pc,width)
        raise AssertionError('missed supplied halt')
    s=run([(0,)],[2,1,0,0,0,0,0,0])
    m=run([(1,1),(0,)],[2,2,0,0,0,C.cI_int(2,1),0,0])
    return s,m

def instantiate(gates,a,d,h,reverse=False):
    values={'a':a,'d':d,'h':h}
    cache={}
    def subst(t):
        if t in cache:return cache[t]
        if t.kind=='VAR':z=values[t.val]
        elif t.kind=='INT':z=t
        elif t.kind=='ADD1':z=A(subst(t.a))
        else:
            l,r=subst(t.a),subst(t.b)
            if t.kind=='P' and reverse:l,r=r,l
            if t.kind=='P' and r.kind in ('M','I'):
                # Normalize only small *closed* seed bounds. Constructors
                # encode naturals: P(m,M(0,1)) and P(m,14) coincide.
                def small(x,depth=0):
                    if depth>2:return False
                    if x.kind=='INT':return x.val<6
                    if x.kind in ('M','I'):return small(x.a,depth+1) and small(x.b,depth+1)
                    return False
                if small(r):r=O(C.eval_scode_int(r,{}))
            if t.kind=='P' and reverse:l,r=r,l
            z={'I':I,'Q':Q,'M':M,'E':E,'J':J,'P':P}[t.kind](l,r)
        cache[t]=z
        return z
    return {name:subst(t) for name,t in gates.items()}

def grouping(gates,spec):
    """Return the tree of groups and the root. Every gate occurs exactly once."""
    children={}
    stack=[]
    for name,_,count in spec:
        assert name in gates and name not in children
        assert type(count) is int and 0<=count<=len(stack)
        if count:
            gate=gates[name]
            assert gate.kind=='I' and gate.b==O(2)
            children[name]=tuple(stack[-count:])
            del stack[-count:]
        else:children[name]=()
        stack.append(name)
    assert set(children)==set(gates) and len(stack)==1
    return children,stack[0]

def grouped(gates,children,root):
    """A parent N(B) with children A1,...,Ar emits N(A1 -> ... -> Ar -> B)."""
    gate=gates[root]
    if not children[root]:return gate
    assert gate.kind=='I' and gate.b==O(2)
    out=gate.a
    for k in reversed(children[root]):
        out=I(grouped(gates,children,k),out)
    return N(out)

def _project(proof,index,count):
    """Derive one positive child or the negative tail (index=count) in Hilbert logic."""
    assert proof.goal.kind=='I' and proof.goal.b==O(2)
    assert 0<=index<=count
    suffix=proof.goal.a
    prefix=[]
    for _ in range(index):
        assert suffix.kind=='I'
        prefix.append(suffix.a)
        suffix=suffix.b
    if index==count:
        # K inserts the previous antecedents in reverse order, giving
        # B -> (A1 -> ... -> Ar -> B). Compose with the negative parent.
        if not prefix:return proof
        cur=hp.p_K(suffix,prefix.pop())
    else:
        # Ex falso and B' give N(Ai) -> (Ai -> suffix).
        assert suffix.kind=='I'
        child,tail=suffix.a,suffix.b
        cur=hp.p_MP(hp.p_Bprime(child,O(2),tail),hp.p_ExFalso(tail))
    for clause in reversed(prefix):
        cur=hp.p_Comp(cur,hp.p_K(cur.goal.b,clause))
    result=hp.p_Comp(cur,proof)
    return result if index==count else hp.p_MP(hp.p_Dne(child),result)

def _equal(u,v):
    """Decide equality in the closed proof-word probes, including numeral aliases.

    Numerical labels above 5 can be written as opaque INT literals or as ordinary
    constructor trees. If a comparison meets one such literal, expand that small
    numeral only. Every nonliteral constructor in these comparisons is injective
    and has its own residue. Unresolved symbolic arithmetic is rejected.
    """
    if u==v:return True
    if u.kind==v.kind=='INT':return False
    if u.kind=='INT' and u.val>=6:return _equal(C.decode_int_to_scode(u.val),v)
    if v.kind=='INT' and v.val>=6:return _equal(u,C.decode_int_to_scode(v.val))
    known=('INT','I','Q','M','E','J','P')
    assert u.kind in known and v.kind in known,(u.kind,v.kind)
    return u.kind==v.kind and _equal(u.a,v.a) and _equal(u.b,v.b)


def _word_checks(Three):
    """Finite sample checks in addition to the general register argument.

    The labels are naturals. They include both truth codes, several small
    compound codes, a large power of two, and an odd 128-bit number.
    """
    zero=O(0)
    values=(0,1,2,3,4,5,6,7,13,14,20,2**32,2**127+17)
    for i,v in enumerate(values):
        a,d,h=map(O,(v,values[(i+3)%len(values)],values[(i+5)%len(values)]))
        old=I(a,d)
        saved=Q(a,h)
        # PA saves the old top and returns a clean proof entry. LA drops one
        # stack item into h while preserving the top and clearing d.
        for mode in ('PA','LA','reset'):
            m=Three([])
            m.t,m.d,m.h=old,a,h
            m.w.appendleft(saved)
            if mode=='PA':hp.run_word_PA(m)
            elif mode=='LA':hp.run_word_LA(m)
            else:
                # Unknown prior d cannot cause an extra raw argument here.
                m.ax_main(zero,O(v+1),h)
                assert m.fall==0
                for _ in range(5):m.shift()
                m.mp(zero)
            assert not m.halted and m.d==zero
            if mode=='LA':assert (m.t,m.h,list(m.w))==(old,saved,[])
            else:assert (m.t,m.h,list(m.w))==(zero,zero,[old,saved])
        # Read each unguarded head by position, covering both endpoints of
        # u <= d, equal labels, the double guard failure, and fresh labels.
        for aa,dd,hh,u in [(a,d,h,zero),(a,a,a,a),(zero,a,a,a)]:
            for steps,want in [(2,C.sAxA16(aa,dd,hh)),
                               (3,C.sAxA5p(aa,dd,hh)),
                               (4,C.sAxA2(dd,hh)),
                               (5,C.sAxA7(aa,dd,hh,u))]:
                m=Three([])
                if u!=zero:m.mp(u)
                m.ax_main(aa,dd,hh)
                for _ in range(steps):m.shift()
                assert not m.halted and m.t==want and m.d==zero
                assert m.fall==int(aa==dd)
        # Two genuine proofs as GEN children, including one whose top is 0.
        for child in (hp.p_ax0(), hp.p_A16(a,d,h)):
            m=Three([])
            m.w.appendleft(saved)
            target=hp.p_GEN(a,child)
            hp.run_proof_on_machine(m,target)
            assert not m.halted and m.t==Q(a,child.goal) and m.d==m.h==zero
            assert m.w[-1]==saved
        # Raw code aligned at an arbitrary nonzero label or at zero.
        tail=[(0,)]*6
        program=pack(([(1,v)] if v else [])+[(0,),(2,0,0,0,v==0)]+tail)
        if v:
            tag,r=C.cUnpair(program-1)
            arg,program=C.cUnpair(r)
            assert tag==1 and arg==v
        tag,program=C.cUnpair(program-1)
        assert tag==0
        tag,program=C.cUnpair(program-1)
        assert tag==2
        for _ in range(2+int(v==0)):
            arg,program=C.cUnpair(program)
            assert arg==0
        assert program==pack(tail)
    print('word samples',len(values),'labels, PA/LA/reset, four heads, GEN and raw suffix',flush=True)

def _proof_words(gates,shift,open_transfer,spec):
    gates=dict(gates)
    expected=[('bind',0),('vmj',0),('a34q',0),('vmq',0),('jtot',4),
              ('found',0),('seed',0),('transfer',0),('hull',4)]
    if spec is None:spec=[(name,0,n) for name,n in expected]
    assert [(name,n) for name,_,n in spec]==expected
    assert shift==0 and open_transfer
    assert gates['hull']==N(C.sCoreQ(*map(C.sVar,'adh')))
    children,root=grouping(gates,spec)
    names=list(children)
    paths={}
    def visit(name,path):
        descendants=children[name]
        paths[name]=path+((len(descendants),) if descendants else ())
        for i,k in enumerate(descendants):visit(k,path+(i,))
    visit(root,())
    print('group projection paths',paths,flush=True)
    reverse=gates['bind'].b.b.b.kind=='Q'
    assert not reverse and gates['seed'].a==gates['seed'].b
    def form(p):return p.b if reverse else p.a
    def rank(p):return p.a if reverse else p.b
    def pure(f,n):return P(n,f) if reverse else P(f,n)
    assert form(gates['bind'].b.b).kind=='Q' and 0<=shift<=2
    @lru_cache(512)
    def gmap(a,d,h):return instantiate(gates,a,d,h,reverse)
    @lru_cache(512)
    def bundle(a,d,h):
        return grouped(gmap(a,d,h),children,root)
    def ax(a,d,h,order):
        assert list(order)==names
        return bundle(a,d,h)
    hp.sG_map=gmap
    hp.sAxG_RDC=ax
    class Three(hp.Enum4Machine):
        def __init__(self,injected):
            super().__init__(names,'none',injected)
            self.fall=0
        def ax_main(self,a,d,h):
            if self.halted:return
            # Encode y=h−old_h, x=d−old_d. Base checks both inequalities.
            # On a=d, append a raw zero MP argument before the tail.
            same_d=_equal(a,d)
            same_h=_equal(a,h)
            self.fall+=int(same_d)
            super().ax_main(a,d,h)
            if same_d or same_h:self.t=O(0)
        def mp(self,target):
            if self.halted:return
            implication=I(self.t,target)
            assert _equal(self.h,implication)==(self.h==implication)
            return super().mp(target)
        def ax_elem_dc(self):
            raise AssertionError('No separate elementarity command')
    _word_checks(Three)
    def refute(label,bot,injections):
        assert bot.goal==O(2)
        final=hp.p_MP(hp.p_ExFalso(O(1)),bot)
        sim=Three(injections)
        hp.run_proof_on_machine(sim,final)
        if not sim.halted:
            hp.run_word_PA(sim);sim.shift();sim.shift()
        assert sim.halted and sim.stats['inject']==len(injections) and sim.stats['elem_dc']==0
        print('symbolic control',label,'stats',sim.stats,'extra raw zeros',sim.fall,flush=True)
    vx,vy,vz=map(O,range(3))
    GateProjection=namedtuple('GateProjection','goal axiom path')
    def extract(name,a=vx,d=vy,h=vz,full=True):
        assert not _equal(a,d) and not _equal(a,h)
        p=axiom=hp.p_G(a,d,h,names)
        k=root
        for i in paths[name]:
            assert p.goal.kind=='I' and p.goal.b==O(2)
            count=len(children[k])
            suffix=p.goal.a
            for _ in range(i):suffix=suffix.b
            expected=N(suffix) if i==count else suffix.a
            p=_project(p,i,count) if full else GateProjection(expected,axiom,paths[name])
            assert p.goal==expected
            if i<count:k=children[k][i]
        assert k==name
        assert p.goal==gmap(a,d,h)[name]
        return p
    for name in names:extract(name,full=False)
    # Exercise the negative-tail projection even if all word probes are children.
    extract(root)
    # Direct access to the two logical heads not requested in the smoke AST.
    for count,goal in [(3,C.sAxA5p(vx,vy,vz)),(4,C.sAxA2(vy,vz))]:
        sim=Three([])
        sim.ax_main(vx,vy,vz)
        for _ in range(count):sim.shift()
        assert not sim.halted and sim.t==goal
    # The joint clause is N(Q(x,J -> L)), where L denies movement
    # at the two designated slots. Under the single closed hypothesis L,
    # K gives J -> L. Generalize x and detach from the actual joint gate.
    joint=extract('jtot',O(4),O(5),O(0))
    hyp=Q(O(3),Q(O(1),I(J(O(3),O(1)),M(O(3),O(1)))))
    antecedent_J=J(O(4),O(0))
    raised=hp.p_MP(hp.p_K(hyp,antecedent_J),hp.p_INJ(hyp))
    antecedent=hp.p_GEN(O(4),raised)
    assert joint.goal==N(antecedent.goal)
    refute('joint movement',hp.p_MP(joint,antecedent),[hyp])
    # One actual seed and one actual binary closure. Both P arguments checked.
    seed=extract('seed',vz,vx,vy)
    atom,bound=form(seed.goal),rank(seed.goal)
    assert atom in (M(vx,vy),M(vy,vx)) and bound.kind=='INT'
    n=bound.val
    assert C.eval_scode_int(atom,{})!=n-1
    bind=extract('bind',O(n-1),atom,atom)
    first=hp.p_MP(bind,seed)
    result=hp.p_MP(first,seed)
    assert result.goal==pure(Q(O(n-1+shift),I(atom,atom)),O(n-1))
    print('seed arity',n,'bind arity',n-1,'shift',shift,flush=True)
    hyp=N(result.goal)
    refute('bind',hp.p_MP(hp.p_INJ(hyp),result),[hyp])
    if open_transfer:
        # For diagonal seeds, build a proof DAG of an arity-two certificate
        # equivalent to M(0,1). The much longer Hilbert *word* below starts
        # with this certificate available as a clearly marked open premise.
        def bind_step(k,left,right):
            inner=form(gates['bind'].b.b).b
            assert inner.kind=='I'
            operands={inner.a.val:form(left.goal),inner.b.val:form(right.goal)}
            # Each operand code is strictly larger than k. This verifies the
            # actual guard, including the case of two identical operands.
            for op in operands.values():
                if op.kind=='M':
                    assert C.eval_scode_int(op,{})>k
                else:
                    assert op.kind=='Q' and op.a.kind=='INT' and op.a.val>k
            # The word for a real projection is tested above. Retain the
            # bundle, index and checked projection in the compact proof DAG.
            p=extract('bind',O(k),operands['d'],operands['h'],full=False)
            for _ in range(2):
                source=next(q for q in (left,right) if q.goal==p.goal.a)
                p=hp.p_MP(p,source)
            assert p.goal==pure(Q(O(k+shift),I(form(left.goal),form(right.goal))),O(k))
            return p
        if gates['seed'].a==gates['seed'].b:
            one=seed;two=extract('seed',vz,vy,vx)
            base,truth=sorted((one,two),key=lambda p:rank(p.goal).val)
            assert base.goal==pure(M(vx,vy),O(14))
            assert truth.goal==pure(M(vy,vx),O(20))
            kmin=2-shift
            for k in range(19,kmin-1,-1):
                if k<14:
                    base=bind_step(k,truth,base)
                    check_purity(form(base.goal),rank(base.goal),shift,atom=M(vx,vy))
                if k>kmin:
                    truth=bind_step(k,truth,truth)
                    check_purity(form(truth.goal),rank(truth.goal),shift,atom=O(0))
            print('transfer premise DAG from 2 seeds and',19-kmin+14-kmin,
                  'bind instances, arity index',rank(base.goal).val,flush=True)
            atom=form(base.goal)
        transfer=gates['transfer']
        slots=[]
        for _ in range(4):
            assert transfer.kind=='I'
            slots.append(transfer.a)
            transfer=transfer.b
        assert transfer.kind=='Q'
        pos,=[i for i,s in enumerate(slots) if s.kind=='P']
        target=form(slots[pos])
        assert target.kind=='VAR'
        a,d,h={'a':(atom,vx,vy),'d':(vx,atom,vy),'h':(vx,vy,atom)}[target.val]
        t=extract('transfer',a,d,h)
        open_terms=[]
        for _ in range(pos):
            open_terms.append(t.goal.a)
            t=hp.p_MP(t,hp.p_INJ(t.goal.a))
        premise=t.goal.a
        assert premise==pure(atom,O(2-shift))
        if gates['seed'].a==gates['seed'].b:
            assert premise==base.goal
            assert hp.p_MP(t,base).goal==t.goal.b
        fired=hp.p_MP(t,hp.p_INJ(premise))
        hyp=N(fired.goal)
        refute('transfer, OPEN P premise',hp.p_MP(hp.p_INJ(hyp),fired),open_terms+[hyp,premise])


def proof_words(gates,shift,open_transfer=True,spec=None):
    """Test the actual symbolic clauses, distinguishing both arguments of P."""
    original_gmap,original_bundle=hp.sG_map,hp.sAxG_RDC
    original_run=hp.run_proof_on_machine
    def run(machine,proof):
        if machine.halted:return 0
        if proof.kind!='GEN':return original_run(machine,proof)
        # The pinned GEN word handles label zero. For v>0, MP(v) with an
        # empty cache sets d=v while leaving the saved proof on the stack.
        zero=O(0)
        assert machine.t==machine.d==machine.h==zero
        old_length=len(machine.w)
        v,child=proof.args
        run(machine,child)
        if machine.halted:return 0
        hp.run_word_PA(machine)
        if machine.halted:return 0
        assert machine.t==machine.d==machine.h==zero and machine.w[0]==child.goal
        if v!=zero:machine.mp(v)
        assert machine.t==machine.h==zero and machine.d==v and machine.w[0]==child.goal
        machine.shift()
        assert machine.h==child.goal
        machine.ax_main(zero,v,child.goal)
        for _ in range(6):machine.shift()
        assert machine.halted or machine.t==proof.goal
        return len(machine.w)-old_length
    hp.run_proof_on_machine=run
    try:
        _proof_words(gates,shift,open_transfer,spec)
    finally:
        hp.sG_map,hp.sAxG_RDC=original_gmap,original_bundle
        hp.run_proof_on_machine=original_run

@lru_cache(512)
def _pure(t):
    """Return free variables in the pure formula and a simplified probe formula."""
    if t.kind=='M':
        assert t.a.kind==t.b.kind=='INT'
        return frozenset((t.a.val,t.b.val)),t
    if t.kind=='I':
        left,x=_pure(t.a)
        right,y=_pure(t.b)
        assert x==y or x==O(0)
        return left|right,O(0) if x==y else y
    assert t.kind=='Q' and t.a.kind=='INT'
    free,v=_pure(t.b)
    assert t.a.val not in free
    return free,v

def check_purity(f,bound,shift,atom):
    assert bound.kind=='INT'
    free,v=_pure(f)
    assert v==atom and all(0<=i<bound.val+shift for i in free)

def _states(table):
    seen={0}
    todo=[0]
    for q in todo:
        for tr in table[q]:
            if tr is None:continue
            w,d,j=tr
            assert w in (0,1) and d in (-1,1) and 0<=j<len(table)
            if j not in seen:
                seen.add(j)
                todo.append(j)
    assert seen==set(range(len(table)))
    assert [(q,b) for q,row in enumerate(table)
            for b,t in enumerate(row) if t is None]==[(44,0)]

def _boot(table,dag,perm):
    """Literal blank-tape clock. Test entire tape at both waypoints."""
    ones=set()
    q=head=0
    result=[]
    goals=[(12,40,[0,2,3,0,0,0,0,6,0]),(21,181,[2]+[0]*8)]
    for step in range(100001):
        if q==36:
            pc,width,logical=goals[len(result)]
            regs=[0]*9
            for i,j in enumerate(perm):regs[j]=logical[i]
            expected=build_canonical_frame(dag.sites()[pc][0],regs,width,head)
            if ones==expected:
                result.append((step,head))
                print(len(table),'blank site',pc,'width',width,'step',step,'head',head)
                if len(result)==2:return result
        tr=table[q][int(head in ones)]
        assert tr is not None
        w,d,q=tr
        (ones.add if w else ones.discard)(head)
        head+=d
    raise AssertionError('Clean command not attained')

def _exterior(dag,old):
    """Precise control transformation outside the separately checked formula block."""
    assert old.size==6228 and dag.size>1076
    n=dag.size
    def pos(j):
        if j<=39:return j
        if 40<=j<=967:return j-1
        if 5449<=j<=5550:return n-110+(j-5449)
        assert 6219<=j<6228,j
        return n+(j-6228)
    for inline in (False,True):
        prog=dag.to_rm_prog(inline_clr=inline)
        legacy=old.to_rm_prog(inline_clr=inline)
        seen=set()
        for i in [*range(39),*range(40,967),*range(5449,5550),*range(6219,6228)]:
            orig=legacy[i]
            actual=prog[pos(i)]
            assert (actual.kind,actual.reg,actual.nxt,actual.zero)==(
                orig.kind,orig.reg,pos(orig.nxt),pos(orig.zero)),(i,pos(i),orig,actual)
            seen.add(pos(i))
        assert seen==set(range(966))|set(range(n-110,n))
        ingress=[(i,j) for i in sorted(seen) for j in (prog[i].nxt,prog[i].zero)
                 if 966<=j<n-110]
        egress={(j) for i in range(966,n-110) for j in (prog[i].nxt,prog[i].zero)
                if j>=0 and j in seen}
        assert ingress==[(965,966)] and egress=={n-110}
        assert all(k.kind in ('INC','DEC') for k in prog[966:n-110])
        for i,yes,no in [(38,39,n-8),(39,40,n-82)]:
            x=prog[i]
            assert (x.kind,x.reg,x.nxt,x.zero)==('DEC',3,yes,no)
    print('control transfer: 1076 matching exterior instructions, raw and inlined;',
          'main body [966,%d), MP at %d, SHIFT prep at %d'%(n-110,n-82,n-8))

def _execute(prog,pc,stops,registers,fuel=300000):
    r=list(registers)
    for _ in range(fuel):
        k=prog[pc]
        if k.kind=='HALT':return -1,r
        if k.kind=='INC':r[k.reg]+=1
        elif k.kind=='DEC':
            if r[k.reg]>0:r[k.reg]-=1
            else:
                pc=k.zero
                if pc in stops:return pc,r
                continue
        else:assert k.kind=='JMP'
        pc=k.nxt
        if pc in stops:return pc,r
    raise AssertionError(('instruction limit',pc,r))

def _dispatch(dag):
    prog=dag.to_rm_prog(inline_clr=True)
    n=dag.size
    stops={40,n-82,n-8}
    counts=Counter()
    for counter in range(2,10):
        r=[counter,3,1,0,5,4,0,0,0]
        pc,out=_execute(prog,21,stops,r)
        assert pc==n-8 and out==[counter+1,3,1,0,5,4,0,0,counter]
        counts['refill']+=1
    for tag in range(9):
        for tail in range(7):
            r=[7,3,1,0,5,4,0,0,1+pair(tag,tail)]
            pc,out=_execute(prog,21,stops,r)
            assert pc==[n-8,n-82,40][min(tag,2)]
            assert out==[7,3,1,max(0,tag-2),5,4,0,0,tail]
            counts['tag']+=1
    for a in range(4):
        for d in range(4):
            for h in range(4):
                for x in range(4):
                    r=[7,1,0,a,d,h,0,0,pair(x,3)]
                    pc,out=_execute(prog,n-110,{21},r)
                    expected=[7,int(a!=d and a!=h),0,0,x if a==d else 0,0,0,0,
                              3 if a==d else pair(x,3)]
                    assert pc==21 and out==expected,(a,d,h,x,out)
                    counts['guard']+=1
                # Test literal suffix encoding, including a raw zero even
                # when two SHIFT commands follow an a=d failure.
                tail=pack([(0,),(0,)])
                pl=pack([(2,a,0,0,a==d),(0,),(0,)])
                tag,args=C.cUnpair(pl-1)
                y,args=C.cUnpair(args)
                x,args=C.cUnpair(args)
                assert (tag,x,y)==(a+2,0,0)
                pc,out=_execute(prog,n-110,{21},[7,1,0,a,d,h,0,0,args])
                assert pc==21 and out[3:]==[0,0,0,0,0,tail]
                counts['alignment']+=1
    print('register checks',dict(counts))

def commands3(table,dag,old,perm,preboot=None):
    """Check the 3-command skeleton, boot clock, dispatch and supplied frames."""
    assert list(perm)==[6,2,0,4,5,7,8,1,3]
    assert len(table)==229 and dag.size==4823 and dag.max_depth()==32
    def encode(tr):
        if tr is None:return '---'
        w,d,q=tr
        return str(w)+('L' if d<0 else 'R')+str(q)
    def digest(t):
        data=''.join(' '.join(map(encode,row))+'\n' for row in t).encode('ascii')
        return sha256(data).hexdigest()
    assert digest(table)=='d16cf84ac81efef5d87dd8169f9d4b8e8df630b18b6b7d9a6b96200fb993ae8a'
    _exterior(dag,old)
    _dispatch(dag)
    _states(table)
    times=_boot(table,dag,perm)
    assert times==[(7266,-8),(71882,-8)]
    if preboot is not None:
        assert len(preboot)==231
        assert digest(preboot)=='075c82f4b023589d93faba866b0830213c28da792909e2c72a5a2b89c01280cc'
        _states(preboot)
        ref=_boot(preboot,dag,perm)
        assert ref==[(7263,-3),(71879,-3)]
        assert len({(t-s,h-g) for (t,h),(s,g) in zip(times,ref)})==1
    frames=literal_positive(table,dag,perm)
    assert frames==((2789,20),(487927,621))
    return times,frames
