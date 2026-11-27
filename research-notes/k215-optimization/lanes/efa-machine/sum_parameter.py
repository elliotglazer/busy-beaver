"""Explicit SUM parameter transport, using only the frozen20 schemas."""
from pathlib import Path
import json
from sum_induction import Build


def sum_congruence(p,initial,summand):
    """Proof transformer: a=a' and b=b' entail SUM(a,b)=SUM(a',b')."""
    a,ap=p.eq(initial);b,bp=p.eq(summand)
    f=p.SUM(a,b);g=p.SUM(ap,bp)
    erase=p.P(p.L,p.C(p.R,p.R))
    witness=p.C(p.ADD,p.P(p.C(p.L,p.R),p.C(b,erase)))
    base=p.trans(p.ax(6,a,b),p.trans(initial,p.sym(p.ax(6,ap,bp))))
    first=p.trans(p.ax(7,a,b),p.same(p.eq(p.ax(7,a,b))[1],p.C(witness,p.D(f))))
    changed=p.right(p.ADD,p.pair_cong(p.refl(g),summand))
    second=p.trans(p.same(p.C(witness,p.D(g)),p.eq(changed)[0]),
        p.trans(changed,p.sym(p.ax(7,ap,bp))))
    return p.mp(p.mp(p.mp(p.ax(19,f,g,witness),base),first),second)


def main():
    p=Build();a,b,h=[p.V(x) for x in ('initial','summand','parameter_map')]
    j=p.pp(p.L,p.cp(h,p.R))
    original=p.SUM(a,b)
    f=p.cp(original,j);g=p.SUM(p.cp(a,h),p.cp(b,j))
    erase=p.pp(p.L,p.cp(p.R,p.R))
    witness=p.cp(p.ADD,p.pp(p.cp(p.L,p.R),p.cp(p.cp(b,j),erase)))
    # Initial values are a(h(x)) on both sides.
    fbase=p.inst(p.ax(6,a,b),h)
    fbase=p.trans(p.same(p.C(f,p.B),p.eq(fbase)[0]),fbase)
    gbase=p.canonical_eq(p.ax(6,p.cp(a,h),p.cp(b,j)))
    base=p.trans(fbase,p.sym(gbase))
    base=p.trans(base,p.same(p.eq(base)[1],p.C(g,p.B)))
    # Both successor equations add b(n,h(x)) to the previous value.
    fstep=p.inst(p.ax(7,a,b),j)
    fstep=p.trans(p.same(p.C(f,p.T),p.eq(fstep)[0]),fstep)
    first=p.trans(fstep,p.same(p.eq(fstep)[1],p.C(witness,p.D(f))))
    gstep=p.canonical_eq(p.ax(7,p.cp(a,h),p.cp(b,j)))
    second=p.trans(p.same(p.C(witness,p.D(g)),p.eq(gstep)[1]),p.sym(gstep))
    second=p.trans(second,p.same(p.eq(second)[1],p.C(g,p.T)))
    transport=p.mp(p.mp(p.mp(p.ax(19,f,g,witness),base),first),second)
    # Use literal unnormalized definitions for a simple independent statement check.
    rawj=p.P(p.L,p.C(h,p.R))
    lhs=p.C(p.SUM(a,b),rawj)
    rhs=p.SUM(p.C(a,h),p.C(b,rawj))
    # These constructor arguments already match the Cartesian normal forms.
    assert p.eq(transport)[1]==rhs
    transport=p.trans(p.same(lhs,p.eq(transport)[0]),transport)
    # A zero summand leaves the initial function unchanged at every bound.
    const_f=p.SUM(a,p.Z);const_g=p.C(a,p.R);old_value=p.C(p.L,p.R)
    zero_base=p.trans(p.ax(6,a,p.Z),p.sym(p.prove(p.C(const_g,p.B),a)))
    zero_first=p.trans(p.ax(7,a,p.Z),p.prove(p.eq(p.ax(7,a,p.Z))[1],p.C(old_value,p.D(const_f))))
    zero_second=p.prove(p.C(old_value,p.D(const_g)),p.C(const_g,p.T))
    zero_sum=p.mp(p.mp(p.mp(p.ax(19,const_f,const_g,old_value),zero_base),zero_first),zero_second)
    old=p.import_facts(Path(__file__).parent/'sum-fragments.json',
                       ['addition_left_zero','predecessor_successor'])
    congruence=sum_congruence(p,old['addition_left_zero'],old['predecessor_successor'])
    cert={'format':'efa-sum-symbolic-AX-MP-v1','nodes':p.a.nodes,'proof':p.rows,
          'schemas':20,'extra_axioms':[],
          'conclusions':{'sum_parameter_transport':{'line':transport,'formula':p.E(lhs,rhs)},
                         'sum_zero_summand':{'line':zero_sum,'formula':p.E(const_f,const_g)},
                         'sum_congruence_example':{'line':congruence,'formula':p.values[congruence]}}}
    here=Path(__file__).parent
    (here/'sum-parameter-transport.json').write_text(json.dumps(cert,separators=(',',':'))+'\n')
    print(json.dumps({'nodes':len(p.a.nodes),'proof_lines':len(p.rows)}))


if __name__=='__main__':main()
