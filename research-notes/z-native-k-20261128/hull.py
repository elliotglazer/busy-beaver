from context import *
from check_cut import original_gate

def make(mode):
    p,h,d='A','H','D'
    mh,md=M(p,h),M(p,d)
    sub=Q(p,I(md,mh))
    reverse=Q(p,I(mh,md))
    same=Q(p,eqv(mh,md)) if 'split' not in mode else W(sub,reverse)
    ext=I(sub,I(reverse,E(h,d))) if 'imp' in mode else I(same,E(h,d))
    equality=E(d,p) if 'back' in mode else E(p,d)
    delta=Q(p,I(mh,O(md,equality)))
    if 'orfirst' in mode:delta=Q(p,I(mh,O(equality,md)))
    if 'neg' in mode:
        delta=Q(p,I(N(md),I(mh,equality)))
    if 'contra' in mode:delta=Q(p,I(N(equality),I(mh,md)))
    after=N(Q(h,I(p,N(M(h,p)))))
    demand=I(p,after) if mode=='identity' else I(p,I(delta,after))
    if 'early' in mode:demand=I(delta,I(p,after))
    step=Q(d,I(sub,Q(h,demand)))
    support=Q(h,I(M(h,p),N(Q(d,I(p,N(step))))))
    point=N(I(p,M(h,p)))
    body=Q(p,I(support,point))
    ev=I(E(h,d),Q(p,E(h,d)))
    mv=I(M(h,d),Q(p,M(h,d)))
    if 'fused' in mode:
        eq=E(h,d)
        if 'eqv' in mode:
            lhs=Q(p,eqv(mh,md))
        else:
            lhs=W(reverse,sub) if 'swap' in mode else W(sub,reverse)
        # (eq or Co) -> forall p eq subsumes atomic equality vacuity.
        head=I(O(eq,lhs) if 'flip' in mode else O(lhs,eq),Q(p,eq))
        if 'short' in mode:head=simplify(head)
        return N(I(head,I(mv,body)))
    orig=N(I(ev,I(mv,body)))
    if mode=='identity':
        assert orig==original_gate()
        return orig
    if 'tail' in mode:return W(orig,ext)
    if 'front' in mode:return W(ext,orig)
    return N(I(ev,I(mv,I(ext,body))))
