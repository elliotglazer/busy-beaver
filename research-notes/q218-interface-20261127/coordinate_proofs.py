"""Emit ordinary T* axiom/UI/MP rows for every finite tree-coordinate update equation."""
from coordinate_translation import eq, get, imp, nodes, path, side, term_vars, update, var


def all_(vars_,body):
    for x in reversed(vars_):
        body=("all",x,body)
    return body


A,B,C=(var(j) for j in (5,6,7))
AXIOMS={
    "ref":all_((5,),eq(A,A)),
    "trans":all_((5,6,7),imp(eq(A,B),imp(eq(B,C),eq(A,C)))),
}
for bit in (0,1):
    AXIOMS["project",bit]=all_((5,6),eq(side(("p",A,B),bit),(B if bit else A)))
    AXIOMS["congr",bit]=all_((5,6),imp(eq(A,B),eq(side(A,bit),side(B,bit))))


def free_vars(f):
    if f[0]=="f": return set()
    if f[0] in ("e","m"): return term_vars(f[1])|term_vars(f[2])
    if f[0]=="i": return free_vars(f[1])|free_vars(f[2])
    if f[0]=="all": return free_vars(f[2])-{f[1]}
    raise ValueError("formula")


def subst_term(t,x,z):
    if t[0]=="v":
        return z if t[1]==x else t
    return (t[0],*(subst_term(a,x,z) for a in t[1:]))


def subst(f,x,z):
    tag=f[0]
    if tag=="f": return f
    if tag in ("e","m"): return (tag,subst_term(f[1],x,z),subst_term(f[2],x,z))
    if tag=="i": return imp(subst(f[1],x,z),subst(f[2],x,z))
    if tag!="all": raise ValueError("formula")
    y=f[1]
    if y==x: return f
    if y in term_vars(z) and x in free_vars(f[2]):
        raise ValueError("capturing substitution")
    return ("all",y,subst(f[2],x,z))


class Proof:
    def __init__(self):
        self.rows=[]
        self.bank={}

    def row(self,kind,form,extra):
        self.rows.append((kind,form,extra))
        return len(self.rows)-1

    def form(self,i):
        return self.rows[i][1]

    def mp(self,m,p):
        _,a,b=self.form(m)
        assert a==self.form(p)
        return self.row("MP",b,(m,p))

    def instance(self,name,terms):
        if name not in self.bank:
            self.bank[name]=self.row("T",AXIOMS[name],name)
        r=self.bank[name]
        for t in terms:
            old=self.form(r)
            assert old[0]=="all"
            new=subst(old[2],old[1],t)
            ui=self.row("UI",imp(old,new),t)
            r=self.mp(ui,r)
        return r


def check(rows):
    for i,(kind,f,extra) in enumerate(rows):
        if kind=="T":
            if AXIOMS.get(extra)!=f: return False
        elif kind=="UI":
            if f[0]!="i" or f[1][0]!="all": return False
            _,x,body=f[1]
            try: target=subst(body,x,extra)
            except ValueError: return False
            if target!=f[2]: return False
        elif kind=="MP":
            m,p=extra
            if not (0<=m<i and 0<=p<i): return False
            if rows[m][1]!=imp(rows[p][1],f): return False
        else: return False
    return bool(rows)


def coordinate_proof(out,n,i,j,e,z):
    source=update(n,i,e,z)
    r=out.instance("ref",(source,))
    left=right=source
    active=True
    updated=path(n,i)
    for depth,bit in enumerate(path(n,j)):
        cong=out.instance(("congr",bit),(left,right))
        r=out.mp(cong,r)
        left=side(left,bit)
        if active:
            assert right[0]=="p"
            step=out.instance(("project",bit),right[1:])
            target=right[2 if bit else 1]
            trans=out.instance("trans",(left,side(right,bit),target))
            r=out.mp(out.mp(trans,r),step)
            right=target
            active=(bit==updated[depth])
        else:
            right=side(right,bit)
    wanted=z if j==i else get(n,j,e)
    assert right==wanted
    assert out.form(r)==eq(get(n,j,source),wanted)
    return r


if __name__=="__main__":
    count=0
    for n in (1,2,3,7,12):
        p=Proof()
        for i in range(n):
            for j in range(n):
                r=coordinate_proof(p,n,i,j,var(2),get(n,(j+1)%n,var(4)))
                assert r==len(p.rows)-1
                count+=1
        assert check(p.rows)
        assert not check(p.rows+[("MP",("f",),(r,r))])
        print(n,"coordinates",len(p.rows),"actual ordinary T/UI/MP rows")
    p=Proof()
    nested=update(7,3,var(2),var(4))
    for j in range(7):
        coordinate_proof(p,7,5,j,nested,get(7,3,var(4)))
    assert check(p.rows)
    print(count,"checked equalities plus seven nested-environment instances")
