"""Ordinary natural-deduction parity packets, with explicit assumption sets and eigenvariables."""
from coordinate_translation import BIND, ENV, F, guard, imp, translate, var
from coordinate_proofs import free_vars, subst


class Packet:
    def __init__(self):
        self.rows=[]

    def add(self,kind,assumptions,form,payload):
        self.rows.append((kind,frozenset(assumptions),form,payload))
        return len(self.rows)-1

    def form(self,row):
        return self.rows[row][2]

    def ctx(self,row):
        return self.rows[row][1]

    def hyp(self,a):
        return self.add("hyp",(a,),a,())

    def intro(self,h,row):
        return self.add("intro",self.ctx(row)-{h},imp(h,self.form(row)),(h,row))

    def mp(self,m,p):
        _,a,b=self.form(m)
        if self.form(p)!=a: raise ValueError("MP boundary")
        return self.add("MP",self.ctx(m)|self.ctx(p),b,(m,p))

    def elim(self,p,t):
        tag,x,body=self.form(p)
        if tag!="all": raise ValueError("universal expected")
        return self.add("elim",self.ctx(p),subst(body,x,t),(p,t))

    def generalize(self,row,target,eigen):
        kind,x,body=target
        if kind!="all" or eigen in free_vars(target): raise ValueError("fresh eigenvariable")
        if any(eigen in free_vars(a) for a in self.ctx(row)): raise ValueError("eigenvariable in premise")
        if self.form(row)!=subst(body,x,var(eigen)): raise ValueError("wrong instance")
        return self.add("gen",self.ctx(row),target,(row,eigen))


def check(rows):
    for i,(r,ctx,f,p) in enumerate(rows):
        if r=="hyp":
            if ctx!=frozenset((f,)) or p!=(): return False
        elif r=="intro":
            h,n=p
            if not 0<=n<i or ctx!=rows[n][1]-{h} or f!=imp(h,rows[n][2]): return False
        elif r=="MP":
            m,n=p
            if not (0<=m<i and 0<=n<i): return False
            if rows[m][2]!=imp(rows[n][2],f) or ctx!=rows[m][1]|rows[n][1]: return False
        elif r=="elim":
            n,t=p
            if not 0<=n<i or rows[n][2][0]!="all" or ctx!=rows[n][1]: return False
            _,x,a=rows[n][2]
            try: value=subst(a,x,t)
            except ValueError: return False
            if value!=f: return False
        elif r=="gen":
            n,h=p
            if not 0<=n<i or f[0]!="all" or ctx!=rows[n][1]: return False
            if h in free_vars(f) or any(h in free_vars(a) for a in ctx): return False
            try: value=subst(f[2],f[1],var(h))
            except ValueError: return False
            if value!=rows[n][2]: return False
        else: return False
    return bool(rows)


def parity_bank(n,forms):
    packet=Packet()
    bank={}
    ordered=[]
    seen=set()
    for f in forms:
        todo=[(f,False)]
        while todo:
            node,ready=todo.pop()
            if node in seen: continue
            if ready:
                ordered.append(node)
                seen.add(node)
                continue
            todo.append((node,True))
            if node[0]=="i":
                todo.extend((child,False) for child in node[1:])
            elif node[0]=="all":
                todo.append((node[2],False))
    e=var(ENV)
    helper=3
    for a in ordered:
        for parity in (0,1):
            start=translate(a,n,e,parity)
            end=translate(a,n,e,1-parity)
            src=packet.hyp(start)
            if a[0] in ("eq","rho","f"):
                line=src
            elif a[0]=="i":
                _,b,c=a
                prem=packet.hyp(end[1])
                bcmp=packet.elim(bank[b,1-parity],e)
                ccmp=packet.elim(bank[c,parity],e)
                line=packet.mp(ccmp,packet.mp(src,packet.mp(bcmp,prem)))
                line=packet.intro(end[1],line)
            else:
                _,i,b=a
                inst=packet.elim(src,var(helper))
                g=guard(n,i,e,var(helper))
                line=packet.mp(inst,packet.hyp(g))
                child=packet.elim(bank[b,1-parity],var(helper))
                line=packet.intro(g,packet.mp(child,line))
                line=packet.generalize(line,end,helper)
            line=packet.intro(start,line)
            target=("all",ENV,imp(start,end))
            bank[a,parity]=packet.generalize(line,target,ENV)
    return packet,bank


def test():
    from random import Random
    rng=Random(9821)
    for n in (1,3,9):
        pool=[F]+[(tag,i,j) for i in range(n) for j in range(n) for tag in ("eq","rho")]
        for k in range(90):
            if k%3:
                pool.append(("all",rng.randrange(n),rng.choice(pool)))
            else:
                pool.append(("i",rng.choice(pool),rng.choice(pool)))
        packet,bank=parity_bank(n,pool)
        assert check(packet.rows)
        assert all(not packet.ctx(i) for i in bank.values())
        assert len(bank)==2*len(set(pool))
        print(n,"coordinates",len(bank),"closed comparisons",len(packet.rows),"ordinary scoped rows")
    p=Packet()
    f=("e",var(3),var(3))
    row=p.hyp(f)
    try:
        p.generalize(row,("all",3,f),3)
    except ValueError:
        pass
    else:
        raise AssertionError("open eigenvariable generalized")
    assert not check(p.rows+[("gen",frozenset((f,)),("all",3,f),(row,3))])

if __name__=="__main__":
    test()
