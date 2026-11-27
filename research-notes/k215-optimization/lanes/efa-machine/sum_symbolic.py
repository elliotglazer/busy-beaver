"""Small symbolic AX/MP derivations for the frozen 20-schema EFA sum algebra.
All proof lines use those literal schemas; arithmetic rewriting records proofs.
Symbolic parameters are schematic ground-term parameters, not extra axioms.
"""
from pathlib import Path
import json

class Arena:
    def __init__(self):self.nodes=[];self.ids={};self.limit=100000
    def put(self,op,*xs):
        node=(op,*xs)
        if node not in self.ids:
            assert len(self.nodes)<self.limit
            self.ids[node]=len(self.nodes);self.nodes.append(node)
        return self.ids[node]

class System:
    def __init__(self):
        self.a=Arena()
        for name in 'Z S L R ADD SUB EXP'.split():setattr(self,name,self.a.put(name))
        self.I=self.P(self.L,self.R);self.B=self.P(self.Z,self.I)
        self.T=self.P(self.C(self.S,self.L),self.R)
    def C(self,a,b):return self.a.put('C',a,b)
    def P(self,a,b):return self.a.put('P',a,b)
    def SUM(self,a,b):return self.a.put('SUM',a,b)
    def E(self,a,b):return self.a.put('E',a,b)
    def Imp(self,a,b):return self.a.put('Imp',a,b)
    def D(self,f):return self.P(self.L,self.P(f,self.R))
    def V(self,n):return self.a.put('parameter',n)
    def axiom(self,i,a,b,c):
        C,P,E,Imp,SUM=self.C,self.P,self.E,self.Imp,self.SUM
        Z,S,L,R,A,U,X=self.Z,self.S,self.L,self.R,self.ADD,self.SUB,self.EXP
        I,B,T,D=self.I,self.B,self.T,self.D
        if i==0:return E(C(C(a,b),c),C(a,C(b,c)))
        if i==1:return E(C(a,I),a)
        if i==2:return E(C(Z,a),Z)
        if i==3:return E(C(L,P(a,b)),a)
        if i==4:return E(C(R,P(a,b)),b)
        if i==5:return E(P(C(L,a),C(R,a)),a)
        if i==6:return E(C(SUM(a,b),B),a)
        if i==7:return E(C(SUM(a,b),T),C(A,P(SUM(a,b),b)))
        if i==8:return E(C(A,P(I,Z)),I)
        if i==9:return E(C(A,P(L,C(S,R))),C(S,A))
        if i==10:return E(C(U,P(I,Z)),I)
        if i==11:return E(C(U,P(Z,I)),Z)
        if i==12:return E(C(U,P(C(S,L),C(S,R))),U)
        if i==13:return E(C(X,Z),C(S,Z))
        if i==14:return E(C(X,S),C(A,P(X,X)))
        if i==15:return Imp(E(c,a),Imp(E(c,b),E(a,b)))
        if i==16:return Imp(E(a,b),E(C(a,c),C(b,c)))
        if i==17:return Imp(E(a,b),E(C(c,a),C(c,b)))
        if i==18:return Imp(E(C(L,a),C(L,b)),Imp(E(C(R,a),C(R,b)),E(a,b)))
        if i==19:return Imp(E(C(a,B),C(b,B)),Imp(E(C(a,T),C(c,D(a))),Imp(E(C(c,D(b)),C(b,T)),E(a,b))))
        raise ValueError('not one of the frozen20schemas')

class Proof(System):
    def __init__(self):
        super().__init__();self.rows=[];self.values=[];self.memo={};self.cart_cache={};self.norm_cache={};self.proof_limit=100000
    def emit(self,row,value):
        if value in self.memo:return self.memo[value]
        assert len(self.rows)<self.proof_limit
        self.rows.append(row);self.values.append(value);self.memo[value]=len(self.rows)-1
        return len(self.rows)-1
    def ax(self,i,a=None,b=None,c=None):
        a=self.Z if a is None else a;b=self.Z if b is None else b;c=self.Z if c is None else c
        return self.emit(['AX',i,a,b,c],self.axiom(i,a,b,c))
    def mp(self,major,minor):
        node=self.a.nodes[self.values[major]]
        assert node[0]=='Imp' and node[1]==self.values[minor]
        return self.emit(['MP',major,minor],node[2])
    def eq(self,p):
        node=self.a.nodes[self.values[p]];assert node[0]=='E';return node[1:]
    def common(self,p,q):
        x,a=self.eq(p);y,b=self.eq(q);assert x==y
        return self.mp(self.mp(self.ax(15,a,b,x),p),q)
    def refl(self,a):
        p=self.ax(1,a);return self.common(p,p)
    def sym(self,p):return self.common(p,self.refl(self.eq(p)[0]))
    def trans(self,p,q):
        a,b=self.eq(p);c,d=self.eq(q);assert b==c,(self.a.nodes[b],self.a.nodes[c])
        if a==b:return q
        if c==d:return p
        return self.common(self.sym(p),q)
    def left(self,p,c):
        a,b=self.eq(p);return self.mp(self.ax(16,a,b,c),p)
    def right(self,c,p):
        a,b=self.eq(p);return self.mp(self.ax(17,a,b,c),p)
    def comp(self,p,q):return self.trans(self.left(p,self.eq(q)[0]),self.right(self.eq(p)[1],q))
    def pair_cong(self,p,q):
        a,b=self.eq(p);c,d=self.eq(q);x,y=self.P(a,c),self.P(b,d)
        l=self.trans(self.trans(self.ax(3,a,c),p),self.sym(self.ax(3,b,d)))
        r=self.trans(self.trans(self.ax(4,a,c),q),self.sym(self.ax(4,b,d)))
        return self.mp(self.mp(self.ax(18,x,y),l),r)
    def distro(self,f,g,h):
        q=self.C(self.P(f,g),h)
        l=self.trans(self.sym(self.ax(0,self.L,self.P(f,g),h)),self.left(self.ax(3,f,g),h))
        r=self.trans(self.sym(self.ax(0,self.R,self.P(f,g),h)),self.left(self.ax(4,f,g),h))
        # Compare the pair-output projections directly with P(C(f,h),C(g,h)).
        target=self.P(self.C(f,h),self.C(g,h))
        l=self.trans(l,self.sym(self.ax(3,self.C(f,h),self.C(g,h))))
        r=self.trans(r,self.sym(self.ax(4,self.C(f,h),self.C(g,h))))
        return self.mp(self.mp(self.ax(18,q,target),l),r)
    def cart(self,t):
        if t in self.cart_cache:return self.cart_cache[t]
        node=self.a.nodes[t]
        if node[0] not in ('C','P'):out=self.refl(t)
        else:
            op,a,b=node
            pa,pb=self.cart(a),self.cart(b)
            out=self.comp(pa,pb) if op=='C' else self.pair_cong(pa,pb)
            current=self.eq(out)[1];op,a,b=self.a.nodes[current]
            rewrite=None
            if op=='C':
                an,bn=self.a.nodes[a],self.a.nodes[b]
                if a==self.Z:rewrite=self.ax(2,b)
                elif b==self.I:rewrite=self.ax(1,a)
                elif a==self.L and bn[0]=='P':rewrite=self.ax(3,bn[1],bn[2])
                elif a==self.R and bn[0]=='P':rewrite=self.ax(4,bn[1],bn[2])
                elif an[0]=='C':rewrite=self.ax(0,an[1],an[2],b)
                elif an[0]=='P':rewrite=self.distro(an[1],an[2],b)
            else:
                an,bn=self.a.nodes[a],self.a.nodes[b]
                if an[0]=='C' and bn[0]=='C' and an[1]==self.L and bn[1]==self.R and an[2]==bn[2]:rewrite=self.ax(5,an[2])
            if rewrite is not None:
                assert self.eq(rewrite)[0]==current
                out=self.trans(out,self.trans(rewrite,self.cart(self.eq(rewrite)[1])))
        self.cart_cache[t]=out;return out
    def instance(self,tag,arg,a=None,b=None,c=None):
        p=self.left(self.ax(tag,a,b,c),arg)
        l,r=self.eq(p)
        return self.trans(self.sym(self.cart(l)),self.trans(p,self.cart(r)))
    def normalize(self,t):
        if t in self.norm_cache:return self.norm_cache[t]
        p=self.cart(t);current=self.eq(p)[1];node=self.a.nodes[current]
        if node[0] in ('C','P'):
            op,a,b=node;pa,pb=self.normalize(a),self.normalize(b)
            changed=self.comp(pa,pb) if op=='C' else self.pair_cong(pa,pb)
            p=self.trans(p,changed);p=self.trans(p,self.cart(self.eq(p)[1]));current=self.eq(p)[1]
        node=self.a.nodes[current];rewrite=None
        if node[0]=='C':
            f,arg=node[1:];an=self.a.nodes[arg]
            if f in (self.ADD,self.SUB) and an[0]=='P':
                x,y=an[1:];xn,yn=self.a.nodes[x],self.a.nodes[y]
                sx=self.I if x==self.S else xn[2] if xn[0]=='C' and xn[1]==self.S else None
                sy=self.I if y==self.S else yn[2] if yn[0]=='C' and yn[1]==self.S else None
                if y==self.Z:rewrite=self.instance(8 if f==self.ADD else 10,x)
                elif f==self.SUB and x==self.Z:rewrite=self.instance(11,y)
                elif f==self.ADD and sy is not None:
                    rewrite=self.instance(9,self.P(x,sy))
                elif f==self.SUB and sx is not None and sy is not None:
                    rewrite=self.instance(12,self.P(sx,sy))
            if f==self.EXP:
                if arg==self.Z:rewrite=self.ax(13)
                elif an[0]=='C' and an[1]==self.S:rewrite=self.instance(14,an[2])
        if rewrite is not None:
            assert self.eq(rewrite)[0]==current,(self.a.nodes[current],self.a.nodes[self.eq(rewrite)[0]])
            p=self.trans(p,self.trans(rewrite,self.normalize(self.eq(rewrite)[1])))
        self.norm_cache[t]=p;return p
    def prove(self,a,b):
        x,y=self.normalize(a),self.normalize(b)
        assert self.eq(x)[1]==self.eq(y)[1],('different normal forms',self.a.nodes[self.eq(x)[1]],self.a.nodes[self.eq(y)[1]])
        return self.trans(x,self.sym(y))
    def induct(self,f,g,w):
        base=self.prove(self.C(f,self.B),self.C(g,self.B))
        first=self.prove(self.C(f,self.T),self.C(w,self.D(f)))
        second=self.prove(self.C(w,self.D(g)),self.C(g,self.T))
        return self.mp(self.mp(self.mp(self.ax(19,f,g,w),base),first),second)


def main():
    p=Proof();C,P=p.C,p.P;Z,S,L,R,A,U=p.Z,p.S,p.L,p.R,p.ADD,p.SUB
    one=C(S,Z);pred=C(U,P(p.I,one));nt=C(U,P(one,p.I))
    facts={}
    facts['predecessor_successor']=p.prove(C(pred,S),p.I)
    facts['zero_test_zero']=p.prove(C(nt,Z),one)
    facts['zero_test_successor']=p.prove(C(nt,S),Z)
    # Addition left-zero by Goodstein, directly from right-recursion axioms.
    f=C(A,P(Z,L));g=L;w=C(S,C(L,R))
    raw=p.induct(f,g,w)
    applied=p.left(raw,P(p.I,Z))
    l,r=p.eq(applied)
    facts['addition_left_zero']=p.trans(p.sym(p.cart(l)),p.trans(applied,p.cart(r)))
    assert p.eq(facts['addition_left_zero'])==(C(A,P(Z,p.I)),p.I)
    # Proper subtraction of a number from itself, with unchanged-step witness.
    raw=p.induct(C(U,P(L,L)),Z,C(L,R))
    applied=p.left(raw,P(p.I,Z));l,r=p.eq(applied)
    facts['subtraction_diagonal']=p.trans(p.sym(p.cart(l)),p.trans(applied,p.cart(r)))
    assert p.eq(facts['subtraction_diagonal'])==(C(U,P(p.I,p.I)),Z)
    cert={'format':'efa-sum-symbolic-AX-MP-v1','nodes':p.a.nodes,'proof':p.rows,
          'conclusions':{k:{'line':v,'formula':p.values[v]} for k,v in facts.items()},
          'schemas':20,'extra_axioms':[],'scope':'small reverse-interpretation fragments, not complete EFA comparison'}
    here=Path(__file__).parent
    (here/'sum-fragments.json').write_text(json.dumps(cert,separators=(',',':'))+'\n')
    print(json.dumps({'nodes':len(p.a.nodes),'proof_lines':len(p.rows),'facts':list(facts)}))

if __name__=='__main__':main()

