"""A finite ordinary proof printer for the native two-box commutation schema."""
from coordinate_translation import ENV,F,TOP,conjunction,eq,get,guard,imp,translate,update,var
from coordinate_proofs import AXIOMS,A,B,Proof,all_,coordinate_proof,free_vars,subst
from coordinate_parity_proofs import Packet


FIXED=AXIOMS|{"sym":all_((5,6),imp(eq(A,B),eq(B,A)))}


class Ordinary(Packet):
    def __init__(self):
        super().__init__()
        self.bank={}

    def ax(self,name):
        if name not in self.bank:
            self.bank[name]=self.add("T",(),FIXED[name],name)
        return self.bank[name]

    def inst(self,name,*terms):
        p=self.ax(name)
        for t in terms:
            p=self.elim(p,t)
        return p

    def dne(self,doubled,wanted):
        if self.form(doubled)!=imp(imp(wanted,F),F):
            raise ValueError("DNE")
        return self.add("DNE",self.ctx(doubled),wanted,(doubled,))

    def symmetry(self,row):
        _,a,b=self.form(row)
        return self.mp(self.inst("sym",a,b),row)

    def trans(self,p,q):
        _,a,b=self.form(p)
        _,b1,c=self.form(q)
        if b!=b1: raise ValueError("transitivity boundary")
        return self.mp(self.mp(self.inst("trans",a,b,c),p),q)

    def pair(self,left,right):
        a,b=self.form(left),self.form(right)
        h=imp(a,imp(b,F))
        conflict=self.mp(self.mp(self.hyp(h),left),right)
        return self.intro(h,conflict)

    def join(self,rows):
        parts=list(rows)
        if not parts:
            return self.intro(F,self.hyp(F))
        while len(parts)>1:
            new=[self.pair(parts[j],parts[j+1]) for j in range(0,len(parts)-1,2)]
            if len(parts)%2: new.append(parts[-1])
            parts=new
        return parts[0]

    def components(self,row):
        reached={}
        todo=[row]
        while todo:
            r=todo.pop()
            f=self.form(r)
            if f==TOP: continue
            if f[0]=="e":
                reached[f]=r
                continue
            _,ab,bottom=f
            tag,a,nb=ab
            assert tag=="i" and bottom==F and nb[0]=="i" and nb[2]==F
            b=nb[1]
            na=imp(a,F)
            neg=self.hyp(na)
            wrong=self.intro(a,self.intro(b,self.mp(neg,self.hyp(a))))
            left=self.dne(self.intro(na,self.mp(r,wrong)),a)
            nr=self.hyp(nb)
            wrong=self.intro(a,nr)
            right=self.dne(self.intro(nb,self.mp(r,wrong)),b)
            todo.extend((left,right))
        return reached

    def read_update(self,n,i,j,e,z):
        ref=Proof()
        desired=coordinate_proof(ref,n,i,j,e,z)
        mapping=[]
        for rule,f,param in ref.rows:
            if rule=="T": row=self.ax(param)
            elif rule=="UI":
                h=f[1]
                row=self.intro(h,self.elim(self.hyp(h),param))
            else:
                row=self.mp(mapping[param[0]],mapping[param[1]])
            assert self.form(row)==f
            mapping.append(row)
        return mapping[desired]


def check(rows):
    for i,(r,ctx,f,p) in enumerate(rows):
        if r=="T":
            if ctx or FIXED.get(p)!=f: return False
        elif r=="hyp":
            if ctx!=frozenset((f,)) or p!=(): return False
        elif r=="intro":
            h,n=p
            if not 0<=n<i or ctx!=rows[n][1]-{h} or f!=imp(h,rows[n][2]): return False
        elif r=="MP":
            m,n=p
            if not(0<=m<i and 0<=n<i): return False
            if rows[m][2]!=imp(rows[n][2],f) or ctx!=rows[m][1]|rows[n][1]: return False
        elif r=="elim":
            n,t=p
            if not 0<=n<i or rows[n][2][0]!="all" or ctx!=rows[n][1]: return False
            _,x,a=rows[n][2]
            try: target=subst(a,x,t)
            except ValueError: return False
            if f!=target: return False
        elif r=="gen":
            n,h=p
            if not 0<=n<i or f[0]!="all" or ctx!=rows[n][1]: return False
            if h in free_vars(f) or any(h in free_vars(a) for a in ctx): return False
            try: value=subst(f[2],f[1],var(h))
            except ValueError: return False
            if value!=rows[n][2]: return False
        elif r=="DNE":
            n,=p
            if not 0<=n<i or ctx!=rows[n][1] or rows[n][2]!=imp(imp(f,F),F): return False
        else: return False
    return bool(rows)


def commute(n,i,j,body,color):
    out=Ordinary()
    e,u,w=var(ENV),var(3),var(4)
    source=translate(("all",i,("all",j,body)),n,e,color)
    target=translate(("all",j,("all",i,body)),n,e,color)
    hsrc=out.hyp(source)
    outer,inner=guard(n,j,e,u),guard(n,i,u,w)
    rout,rin=out.hyp(outer),out.hyp(inner)
    if i==j:
        v=u
        first,second=rout,rin
    else:
        z=get(n,i,w)
        v=update(n,i,e,z)
        outer_eq=out.components(rout)
        inner_eq=out.components(rin)
        readings=[out.read_update(n,i,h,e,z) for h in range(n)]
        first=out.join(out.symmetry(readings[h]) for h in range(n) if h!=i)
        final=[]
        for h in range(n):
            if h==j: continue
            row=readings[h]
            if h!=i:
                row=out.trans(row,outer_eq[eq(get(n,h,e),get(n,h,u))])
                row=out.trans(row,inner_eq[eq(get(n,h,u),get(n,h,w))])
            final.append(row)
        second=out.join(final)
    assert out.form(first)==guard(n,i,e,v) and out.form(second)==guard(n,j,v,w)
    mid=out.mp(out.elim(hsrc,v),first)
    value=out.mp(out.elim(mid,w),second)
    after=subst(target[2],target[1],u)
    universal=after[2]
    line=out.generalize(out.intro(inner,value),universal,4)
    line=out.generalize(out.intro(outer,line),target,3)
    line=out.intro(source,line)
    line=out.generalize(line,("all",ENV,imp(source,target)),ENV)
    assert not out.ctx(line)
    return out


def test():
    total=0
    for n in (1,2,4,7):
        for i,j in {(0,0),(0,n-1),(n-1,0)}:
            body=("i",("all",i,("rho",j,i)),("all",j,("all",i,("eq",i,j))))
            for color in (0,1):
                packet=commute(n,i,j,body,color)
                assert check(packet.rows)
                total+=len(packet.rows)
        print(n,"coordinates, exact H2 closed in both parities")
    print(total,"checked ordinary proof rows")
    f=eq(var(3),var(3))
    fake=[("hyp",frozenset((f,)),f,()),("gen",frozenset((f,)),("all",3,f),(0,3))]
    assert not check(fake)

if __name__=="__main__":
    test()
