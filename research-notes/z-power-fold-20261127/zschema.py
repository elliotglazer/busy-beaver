"""Numerical formulas for the Z compression experiments. The prior backend executes each word."""
import sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
DONOR=HERE.parent/"z-diagonal-chang-20261127"
sys.path.insert(0,str(DONOR/"direct"))
import importlib.util
layout_spec=importlib.util.spec_from_file_location('grammar',HERE/'layout.py')
layout_module=importlib.util.module_from_spec(layout_spec)
layout_spec.loader.exec_module(layout_module)
sys.modules['grammar']=layout_module
from frozen_formula import I,Q,M,E,N,W,O,eqv,ex,bundle
from price import assemble,symbolic
from build import build,replay,blank,export,digest
from covered import live_arms,fold

def parts(mode):
    # 1 and 2 are the two argument labels of the matrix. Local variables
    # are reused only where the old meanings have no free occurrences.
    x,a,b,t,k=1,2,3,4,5
    out=('+','A',3)
    def eq(i,j,lab):
        return Q(lab,eqv(M(lab,i),M(lab,j)))
    def sub(i,j,lab):
        return Q(lab,I(M(lab,i),M(lab,j)))
    def allin(i,s,f):return Q(i,I(M(i,s),f))
    empty=Q(x,N(M(x,a)))
    full=Q(x,'A')
    vac1=I(E('H','D'),Q('A',E('H','D')))
    vac2=I(M('H','D'),Q('A',M('H','D')))
    sym=I(E('H','D'),E('D','H'))
    # Two free labels in the comparison are supplied by universal closure.
    ext=Q(x,Q(a,I(eq(x,a,b),Q(b,I(M(x,b),M(a,b))))))
    def induct(w):
        e=ex(x,W(M(x,w),Q(a,N(M(a,x)))))
        def successor(i,j):
            return Q(t,eqv(M(t,j),O(M(t,i),eq(t,i,a))))
        step=allin(x,w,ex(b,W(M(b,w),successor(x,b))))
        return e,step
    w=k
    e,step=induct(w)
    inf=ex(w,W(e,step))
    # Coverage and soundness share the output and the element binder.
    low=I(sub(x,a,b),I('A',M(x,out)))
    upper=I(M(x,out),'A')
    # y uses label 2 only inside the antecedent. The matrix's free a survives.
    sat=I(ex(a,W(M(a,out),eq(a,x,b))),'A')
    saturated=mode.startswith('sat')
    upper=sat if saturated else upper
    def sandwich():return ex(out,Q(x,W(upper,low)))
    if mode.endswith('-shared'):
        # w is the same witness as the bounding collection. The auxiliary seed
        # uses its own safe small labels; no opaque matrix is inside its scope.
        # Use a separate fixed bound for successor closure to avoid collision
        # with the dynamic output when p is small (the matrix is then not full
        # in general, but soundness must cover every code).
        out=('+','A',6)
        low=I(sub(x,a,b),I('A',M(x,out)))
        upper=I(ex(a,W(M(a,out),eq(a,x,b))),'A') if saturated else I(M(x,out),'A')
        _,next_step=induct(out)
        ax=ex(out,W(Q(x,W(upper,low)),I(empty,I(full,next_step))))
        items=[ax] if saturated else [ext,ax]
    else:
        items=[inf,sandwich()] if saturated else [ext,inf,sandwich()]
    return vac1,vac2,sym,items

def term(mode):
    if mode=="unchanged-Z":
        from frozen_formula import formula
        from price import clean
        return clean(formula("power",True))
    if mode=="donor-K":
        from check_cut import original_gate
        return original_gate()
    if mode.startswith("ablate-"):
        from frozen_formula import formula
        from price import clean
        tree=clean(formula('power',True))
        def nn(node):return node[1]
        def split(node):
            n=nn(node);return n[1],nn(n[2])
        target=nn(tree);v1=target[1];v2=target[2][1]
        sym,other=split(nn(target[2][2]))
        ext,other=split(other);inf,powrow=split(other)
        rows={'ablate-no-ext':[inf,powrow],'ablate-no-inf':[ext,powrow],'ablate-filter':[powrow],'ablate-logic':[sym]}[mode]
        if mode=="ablate-logic":return N(I(v1,I(v2,N(sym))))
        return N(I(v1,I(v2,N(W(sym,bundle(rows))))))
    if mode.startswith("small"):return simplify(compact(mode))
    if mode.startswith("compact"):return compact(mode)
    v1,v2,sym,items=parts(mode)
    return N(I(v1,I(v2,N(W(sym,bundle(items))))))

def compact(mode):
    x,a=1,2
    p='A'
    out=('+',p,3)
    v1,v2,sym,_=parts('plain')
    def sub(l,r,k):return Q(k,I(M(k,l),M(k,r)))
    def eq(l,r,k):return Q(k,eqv(M(k,l),M(k,r)))
    def ain(v,w,body):return Q(v,I(M(v,w),body))
    upper=I(ex(2,W(M(2,out),eq(2,1,3))),p)
    lower=I(sub(1,2,3),I(p,M(1,out)))
    # The two antecedents share no bound occurrences of the output.
    empty=Q(1,N(M(1,2)))
    full=Q(1,p)
    if 'frege' in mode:
        def seed(w):
            trans=ain(1,w,sub(1,w,2))
            if 'gap' in mode:
                # An explicit witness in y minus x expresses strictness.
                strict=W(sub(1,2,3),ex(3,W(M(3,2),N(M(3,1)))))
            else:
                strict=N(I(sub(1,2,3),sub(2,1,3)))
            ascent=ain(1,w,ex(2,W(M(2,w),strict)))
            if 'fuse' in mode:
                step=Q(2,I(M(2,w),I(sub(1,2,3),sub(2,1,3))))
                return ain(1,w,N(I(sub(1,w,2),step)))
            return W(trans,ascent)
    else:
        def seed(w):
            # Three variable names suffice. Variable 2 is reused strictly
            # inside the incoming-incidence comparison.
            if 'oneway' in mode:
                succ=bundle([M(1,2),sub(1,2,3),ain(3,2,O(M(3,1),eq(3,1,2)))])
            else:
                succ=Q(3,eqv(M(3,2),O(M(3,1),eq(3,1,2))))
            return ain(1,w,ex(2,W(M(2,w),succ)))
    if 'anchor' in mode:
        upper=I(M(1,out),p)
        transfer=W(M(2,out),sub(2,1,3))
        if 'fact' in mode:
            lower=I(sub(1,2,3),I(N(M(1,out)),W(N(p),N(transfer))))
        else:
            lower=I(sub(1,2,3),I(O(p,transfer),M(1,out)))
    if 'split' in mode:
        sch=ex(out,Q(x,W(upper,lower)))
        # Ordinary Z proves the finite seed for Frege by choosing omega.
        # Nonemptiness for both versions is delivered by a literal empty member.
        f=ex(3,W(ex(1,W(M(1,3),Q(2,N(M(2,1))))),seed(3)))
        items=[f,sch]
    else:
        if 'tower' in mode:
            # F_s(y) contains exactly those z in s with z subseteq y.
            # Use label 3 for z, and reuse label 1 strictly inside its subset.
            # Here output can coincide with label 3 for p=0; keep that binder fresh.
            out=('+',p,4)
            low=I(sub(1,2,3),I(p,M(1,out)))
            upper=I(M(1,out),p)
            lower=I(sub(1,2,3),I(O(p,W(M(2,out),sub(2,1,3))),M(1,out)))
            relation=Q(3,eqv(M(3,1),W(M(3,out),sub(3,2,1))))
            parents=ex(2,W(M(2,out),relation))
            closure=Q(x,I(p,I(parents,M(1,out)))) if 'select' in mode else I(full,Q(x,I(parents,M(1,out))))
            sch=ex(out,W(Q(x,W(upper,lower)),I(empty,closure)))
        elif 'select' in mode:
            # The filter is outside every auxiliary quantifier except its
            # intended element binder and the fresh output binder.
            if 'ord' in mode:
                trans=ain(1,3,sub(1,3,2))
                suc=Q(3,eqv(M(3,1),W(sub(3,2,1),trans)))
            else:
                suc=Q(3,eqv(M(3,1),O(M(3,2),eq(3,2,1))))
            parents=ex(2,W(M(2,out),suc))
            closure=Q(x,I(p,I(parents,M(1,out))))
            sch=ex(out,W(Q(x,W(upper,lower)),I(empty,closure)))
        else:
            grow=I(full,I(empty,seed(out))) if 'testrev' in mode else I(empty,I(full,seed(out)))
            filt=Q(x,W(lower,upper) if 'rowrev' in mode else W(upper,lower))
            sch=ex(out,W(grow,filt) if 'seedfirst' in mode else W(filt,grow))
        items=[sch]
    if 'joint' in mode:
        eqhead=I(E('H','D'),W(Q('A',E('H','D')),E('D','H')))
        return bundle([eqhead,v2,bundle(items)] if "headrev" in mode else [v2,eqhead,bundle(items)])
    return N(I(v1,I(v2,N(W(sym,bundle(items))))))

def simplify(t):
    if not isinstance(t,tuple):return t
    op,l,r=t
    if op=='+':return t
    l=simplify(l);r=simplify(r)
    def neg(z):return isinstance(z,tuple) and z[0]=='I' and z[2]==1
    if op=='I' and neg(l) and r==1:
        return l[1]
    if op=='I' and neg(l) and neg(r):
        return simplify(I(r[1],l[1]))
    return (op,l,r)
