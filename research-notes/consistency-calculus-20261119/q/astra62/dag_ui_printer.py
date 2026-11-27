"""Emit actual ordinary H_Q lines for the UI witness-elimination step of DAG-UI.md."""
from projection import q
from vacuity import free

class Derivation:
    def __init__(self):
        self.rows=[]

    def put(self,k,f,ann=()):
        self.rows.append((k,f,list(ann)))
        return len(self.rows)-1

    def f(self,i):return self.rows[i][1]

    def mp(self,i,j):
        formula=self.f(i)
        assert formula[0]=="i" and formula[1]==self.f(j)
        return self.put(9,formula[2],(i,j))

    def generalize(self,i,b):
        return self.put(10,q.All(b,self.f(i)),(i,b))

    def specialize_same(self,i):
        a=self.f(i);assert a[0]=="q"
        ann=q.tokens(q.Var(a[1]))
        ui=self.put(4,q.Imp(a,a[2]),[len(ann),*ann])
        return self.mp(ui,i)

    def lift(self,h,i):
        a=self.f(i)
        return self.mp(self.put(0,q.Imp(a,q.Imp(h,a))),i)

    def ident(self,a):
        aa=q.Imp(a,a)
        k=self.put(0,q.Imp(a,q.Imp(aa,a)))
        l=self.put(0,q.Imp(a,aa))
        return self.mp(self.mp(self.put(1,q.Imp(self.f(k),q.Imp(self.f(l),aa))),k),l)

    def subst_mp(self,h,major,minor):
        a=self.f(minor)[2];b=self.f(major)[2][2]
        assert self.f(major)==q.Imp(h,q.Imp(a,b)) and self.f(minor)==q.Imp(h,a)
        s=self.put(1,q.Imp(self.f(major),q.Imp(self.f(minor),q.Imp(h,b))))
        return self.mp(self.mp(s,major),minor)

    def discharge(self,h):
        d=Derivation();mapping=[]
        for k,f,ann in self.rows:
            if k==-1 and h==f:
                i=d.ident(h)
            elif k==9:
                i=d.subst_mp(h,mapping[ann[0]],mapping[ann[1]])
            elif k==10:
                j,b=ann
                assert not free(b,h)
                z=d.generalize(mapping[j],b)
                uni_h=q.All(b,h);uni_f=q.All(b,self.f(j))
                dist=d.put(5,q.Imp(d.f(z),q.Imp(uni_h,uni_f)))
                arrow=d.mp(dist,z)
                v=d.put(6,q.Imp(h,uni_h))
                i=d.subst_mp(h,d.lift(h,arrow),v)
            else:
                i=d.lift(h,d.put(k,f,ann))
            mapping.append(i)
        return d

def print_elimination(b,V,A,D):
    assert not free(b,D)
    U=q.All(b,A); S=q.All(b,q.Imp(V,q.Imp(A,D))); E=q.Exists(b,V)
    d=Derivation()
    u,s,e,nd,v=[d.put(-1,h) for h in (U,S,E,q.Not(D),V)]
    av=d.specialize_same(u); body=d.specialize_same(s)
    d.mp(nd,d.mp(d.mp(body,v),av))
    d=d.discharge(V)
    general=d.generalize(len(d.rows)-1,b)
    e=d.put(-1,E)
    d.mp(e,general)
    d=d.discharge(q.Not(D))
    ndn=len(d.rows)-1
    # Obtain (not D -> D) under the existing assumptions.
    ef=d.put(3,q.Imp(q.F,D)); nt=q.Not(D)
    toD=d.subst_mp(nt,d.lift(nt,ef),ndn)
    peirce=d.put(2,q.Imp(q.Imp(q.Imp(D,q.F),D),D))
    d.mp(peirce,toD)
    for h in (E,S,U):d=d.discharge(h)
    assert d.f(len(d.rows)-1)==q.Imp(U,q.Imp(S,q.Imp(E,D)))
    # Deduction creates many unused weakened hypotheses. Delete them and reindex.
    keep={len(d.rows)-1};work=list(keep)
    while work:
        j=work.pop();k,_,ann=d.rows[j]
        for i in ann if k==9 else ann[:1] if k==10 else ():
            if i not in keep:keep.add(i);work.append(i)
    ids={v:i for i,v in enumerate(sorted(keep))};out=[]
    for j in sorted(keep):
        k,f,ann=d.rows[j]
        if k==9:ann=[ids[a] for a in ann]
        if k==10:ann=[ids[ann[0]],ann[1]]
        out.append((k,f,ann))
    return out
