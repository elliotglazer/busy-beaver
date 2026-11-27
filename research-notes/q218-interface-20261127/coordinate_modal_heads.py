"""Ordinary bounded-name proof packets for the remaining arbitrary-parameter native heads."""
from coordinate_translation import ENV,F,eq,get,guard,imp,translate,var
from coordinate_proofs import subst
from coordinate_parity_proofs import parity_bank
from coordinate_commutation import Ordinary,check


def raw_neg(a):
    return ("i",a,F)


def close(out,row,form):
    if out.form(row)!=form:
        raise ValueError("wrong open endpoint")
    line=out.generalize(row,("all",ENV,form),ENV)
    if out.ctx(line):
        raise ValueError("open assumption at proof root")
    return line


def h1(n,i,a,p):
    out=Ordinary()
    e,u=var(ENV),var(3)
    qa=("all",i,a)
    src=translate(raw_neg(("all",i,raw_neg(qa))),n,e,p)
    value=translate(a,n,e,p)
    s=out.hyp(src)
    no=out.hyp(imp(value,F))
    box=src[1]
    inner=subst(box[2],box[1],u)
    g,source_q=inner[1],inner[2][1]
    gr=out.hyp(g)
    coords=out.components(gr)
    rev=out.join(out.symmetry(coords[eq(get(n,j,e),get(n,j,u))])
                 for j in range(n) if j!=i)
    rq=out.hyp(source_q)
    pa=out.mp(out.elim(rq,e),rev)
    bot=out.mp(no,pa)
    line=out.intro(g,out.intro(source_q,bot))
    line=out.generalize(line,box,3)
    bot=out.mp(s,line)
    line=out.dne(out.intro(imp(value,F),bot),value)
    close(out,out.intro(src,line),imp(src,value))
    return out


def h6(n,i,a,b,p):
    out=Ordinary()
    e,u=var(ENV),var(3)
    qa,qab,qb=[translate(("all",i,c),n,e,p) for c in (a,("i",a,b),b)]
    ra,rab,g=out.hyp(qa),out.hyp(qab),out.hyp(guard(n,i,e,u))
    v=out.mp(out.mp(out.elim(rab,u),g),out.mp(out.elim(ra,u),g))
    v=out.generalize(out.intro(out.form(g),v),qb,3)
    close(out,out.intro(qa,out.intro(qab,v)),imp(qa,imp(qab,qb)))
    return out


def h9(n,a,b,c,v,p):
    out=Ordinary()
    aa,bb,cc,vv=[translate(z,n,var(ENV),p) for z in (a,b,c,v)]
    first=imp(imp(cc,vv),aa)
    second=imp(aa,cc)
    h,j=out.hyp(first),out.hyp(second)
    nc=imp(cc,F)
    neg=out.hyp(nc)
    bot=out.mp(neg,out.hyp(cc))
    explosion=out.dne(out.intro(imp(vv,F),bot),vv)
    c_to_v=out.intro(cc,explosion)
    bot=out.mp(neg,out.mp(j,out.mp(h,c_to_v)))
    p_c=out.dne(out.intro(nc,bot),cc)
    row=out.intro(first,out.intro(second,out.intro(bb,p_c)))
    close(out,row,imp(first,imp(second,imp(bb,cc))))
    return out


def four(n,i,a,p):
    out=Ordinary()
    previous,bank=parity_bank(n,[a])
    out.rows.extend(previous.rows)
    e,u,w=var(ENV),var(3),var(4)
    qa=translate(("all",i,a),n,e,p)
    qqa=translate(("all",i,("all",i,a)),n,e,p)
    s=out.hyp(qa)
    g,h=guard(n,i,e,u),guard(n,i,u,w)
    left=out.components(out.hyp(g))
    right=out.components(out.hyp(h))
    both=out.join(out.trans(left[eq(get(n,j,e),get(n,j,u))],
                            right[eq(get(n,j,u),get(n,j,w))]) for j in range(n) if j!=i)
    at_w=out.mp(out.elim(s,w),both)
    final=out.mp(out.elim(bank[a,1-p],w),at_w)
    inside=subst(qqa[2],qqa[1],u)[2]
    r=out.generalize(out.intro(h,final),inside,4)
    r=out.generalize(out.intro(g,r),qqa,3)
    close(out,out.intro(qa,r),imp(qa,qqa))
    return out


def gen(n,i,a,p):
    out=Ordinary()
    e,u=var(ENV),var(3)
    identity=("i",a,a)
    base=translate(a,n,e,1-p)
    initial=out.intro(base,out.hyp(base))
    prev=close(out,initial,translate(identity,n,e,1-p))
    wanted=translate(("all",i,identity),n,e,p)
    body=out.elim(prev,u)
    g=guard(n,i,e,u)
    whole=out.generalize(out.intro(g,body),wanted,3)
    close(out,whole,wanted)
    return out


def main():
    count,total=0,0
    for n in (1,3,6):
        i=n-1
        a=("all",0,("i",("rho",0,i),("eq",i,0)))
        b=("i",F,("all",i,a))
        c=("all",i,("all",0,a))
        for p in (0,1):
            for packet in (h1(n,i,a,p),h6(n,i,a,b,p),h9(n,a,b,c,a,p),
                           four(n,i,a,p),gen(n,i,a,p)):
                assert check(packet.rows)
                count+=1
                total+=len(packet.rows)
        print(n,"coordinate H1/H6/H9/Four/GEN packets checked")
    print(count,"closed packets;",total,"ordinary rows")

if __name__=="__main__":
    main()
