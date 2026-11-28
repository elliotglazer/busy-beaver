"""Independent scoped formulas for the native K outputs, also when h and d alias."""
from context import *
from oracle import imp,neg,conj,either,iff,all_,exists,mem,eq,filt,canonical
from candidates import gate

def reference(mode,alias):
    h='h';d=h if alias else 'd';p='output'
    r=filt
    def sub(x,y):return all_('t',imp(mem('t',x),mem('t',y)))
    def eligible(x,y):
        return all_('t',imp(mem('t',y),either(mem('t',x),eq(x,'t') if 'back' in mode else eq('t',x))))
    z,pred,u,v,w='member','predecessor','request','available','returned'
    rd=lambda x,y: r(y,y) if alias else r(x,y)
    returned=exists(w,conj(rd(u,w),mem(w,p)))
    bound=eligible(v,v) if alias else eligible(u,v)
    required=all_(v,imp(conj(rd(u,v),bound),returned))
    closure=all_(u,imp(sub(u,u if alias else z),required))
    supported=exists(pred,conj(r(pred,pred) if alias else r(pred,z),closure))
    hull=exists(p,conj(all_(z,imp(mem(z,p),supported)),imp(r(d,h),mem(h,p))))
    ceq=all_('t',iff(mem('t',h),mem('t',d)))
    # Some programs write the two inclusions separately, equivalent by FOL.
    if ('fused' in mode and 'eqv' not in mode) or ('fused' not in mode and ('imp' in mode or 'split' in mode)):
        ceq=conj(sub(d,h),sub(h,d))
    e=eq(h,d);vacuous=all_(p,e);m=mem(h,d);vacm=imp(m,all_(p,m))
    if 'fused' in mode:return conj(imp(either(e,ceq),vacuous),vacm,hull)
    return conj(imp(e,vacuous),vacm,imp(ceq,e),hull)

def decode(t,alias):
    names={'H':'h','D':'h' if alias else 'd','A':'output'}
    if t=='A':return filt(names['D'],names['H'])
    if t==1:return ('false',)
    op,l,r=t
    if op=='Q':return all_(names[r],decode(l,alias))
    if op=='I':return imp(decode(l,alias),decode(r,alias))
    return {'E':eq,'M':mem}[op](names[l],names[r])

def check(mode):
    t=gate(mode)
    for alias in [False,True]:
        env=['h','output'] if alias else ['h','d','output']
        assert canonical(decode(t,alias),env)==canonical(reference(mode,alias),env),(mode,alias)
    return True
