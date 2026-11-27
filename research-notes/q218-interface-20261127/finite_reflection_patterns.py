"""Emit genuine shared-line Q proofs of Boolean assignment patterns and their conflicts."""
from itertools import product
from normalized_proof import annotation,q
from shallow_ui_normal import substitute


def neg(a):
    return q.Imp(a,q.F)


def exists(x,a):
    return neg(q.All(x,neg(a)))


def and_(a,b):
    return neg(q.Imp(a,neg(b)))


def balanced(parts):
    parts=list(parts)
    while len(parts)>1:
        nxt=[and_(parts[i],parts[i+1]) for i in range(0,len(parts)-1,2)]
        if len(parts)%2: nxt.append(parts[-1])
        parts=nxt
    return parts[0]


class G:
    def __init__(self):
        self.rows=[]

    def add(self,k,a,refs=()):
        self.rows.append((k,a,list(refs)))
        return len(self.rows)-1

    def at(self,i):
        return self.rows[i][1]

    def mp(self,m,p):
        tag,a,b=self.at(m)
        assert tag=="i" and a==self.at(p)
        return self.add(9,b,(m,p))

    def assume(self,a):
        return self.add(-1,a)

    def lift(self,h,i):
        a=self.at(i)
        return self.mp(self.add(0,q.Imp(a,q.Imp(h,a))),i)

    def ident(self,a):
        aa=q.Imp(a,a)
        k=self.add(0,q.Imp(a,q.Imp(aa,a)))
        l=self.add(0,q.Imp(a,aa))
        s=self.add(1,q.Imp(self.at(k),q.Imp(self.at(l),aa)))
        return self.mp(self.mp(s,k),l)

    def discharge(self,h):
        out=G()
        rows=[]
        for rule,f,refs in self.rows:
            if rule==-1 and f==h:
                row=out.ident(h)
            elif rule==9:
                m,p=[rows[j] for j in refs]
                s=out.add(1,q.Imp(out.at(m),q.Imp(out.at(p),q.Imp(h,f))))
                row=out.mp(out.mp(s,m),p)
            else:
                assert not refs
                row=out.lift(h,out.add(rule,f))
            rows.append(row)
        return out

    def splice(self,lcl,stubs):
        mapped=[]
        for k,f,refs in lcl.rows:
            row=stubs[f] if k==-1 else self.add(k,f,[mapped[j] for j in refs])
            mapped.append(row)
        return mapped[-1]

    def ui(self,h,t):
        _,x,g=h
        return self.add(4,q.Imp(h,substitute(g,x,t)),annotation(t))

    def instance(self,index,args,theory=False):
        root=(q.Q_AXIOMS if theory else q.EQ_AXIOMS)[index]
        r=self.add(8 if theory else 7,root,(index,))
        for t in args:
            r=self.mp(self.ui(self.at(r),t),r)
        return r

    def pair(self,left,right):
        a,b=self.at(left),self.at(right)
        h=q.Imp(a,neg(b))
        local=G()
        local.mp(local.mp(local.assume(h),local.assume(a)),local.assume(b))
        return self.splice(local.discharge(h),{a:left,b:right})

    def existential(self,known,x,body,witness):
        h=q.All(x,neg(body))
        ui=self.ui(h,witness)
        local=G()
        local.mp(local.mp(local.assume(self.at(ui)),local.assume(h)),
                 local.assume(self.at(known)))
        return self.splice(local.discharge(h),{self.at(ui):ui,self.at(known):known})


def pattern(bits):
    m=len(bits)
    labels=list(range(11,11+m))
    constants=[q.Succ(q.Z) if b else q.Z for b in bits]
    out=G()
    facts=[out.instance(0,[t]) for t in constants]
    while len(facts)>1:
        nxt=[out.pair(facts[i],facts[i+1]) for i in range(0,len(facts)-1,2)]
        if len(facts)%2: nxt.append(facts[-1])
        facts=nxt
    end=facts[0]
    for j in reversed(range(m)):
        atoms=[q.Eq(constants[k] if k<j else q.Var(labels[k]),constants[k]) for k in range(m)]
        body=balanced(atoms)
        for h in reversed(labels[j+1:]):
            body=exists(h,body)
        end=out.existential(end,labels[j],body,constants[j])
    assert end==len(out.rows)-1
    q.check_fields(q.proof_fields(out.rows),require_refutation=False)
    return out


def conflict(label):
    out=G()
    x,z,one=q.Var(label),q.Z,q.Succ(q.Z)
    a,b=q.Eq(x,z),q.Eq(x,one)
    sym=out.instance(1,[x,one])
    trans=out.instance(2,[one,x,z])
    apart=out.instance(0,[z],theory=True)
    local=G()
    rs,rt,rn=[local.assume(out.at(i)) for i in (sym,trans,apart)]
    aa,bb=local.assume(a),local.assume(b)
    backwards=local.mp(rs,bb)
    equal=local.mp(local.mp(rt,backwards),aa)
    local.mp(rn,equal)
    row=out.splice(local.discharge(b).discharge(a),{out.at(i):i for i in (sym,trans,apart)})
    assert out.at(row)==q.Imp(a,q.Imp(b,q.F))
    q.check_fields(q.proof_fields(out.rows),require_refutation=False)
    return out


def main():
    checked=0
    for m in range(1,6):
        end=set()
        counts=[]
        for bits in product((0,1),repeat=m):
            out=pattern(bits)
            end.add(out.at(-1))
            counts.append(len(out.rows))
            checked+=1
        assert len(end)==2**m
        cf=conflict(11+m-1)
        print(m,len(end),"patterns, at most",max(counts),"ordinary rows; conflict",len(cf.rows))
    wide=pattern(tuple(j%2 for j in range(14)))
    print(checked,"complete ordinary pattern proofs plus one fourteen-variable proof of",len(wide.rows),"rows")

if __name__=="__main__":
    main()
