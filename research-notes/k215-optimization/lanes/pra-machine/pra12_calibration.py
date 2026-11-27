"""Uniform AX/MP proof generators for the exact twelve-template iteration basis.
The cartesian proof bookkeeping adapts the sibling EFA sum_symbolic.py, but all
axiom schemas here are the frozen PRA twelve, with eta explicitly derived.
"""
from pathlib import Path
import json

class Arena:
    def __init__(self):self.nodes=[];self.ids={}
    def put(self,op,*xs):
        node=(op,*xs)
        if node not in self.ids:
            assert len(self.nodes)<30000
            self.ids[node]=len(self.nodes);self.nodes.append(node)
        return self.ids[node]

class System:
    def __init__(self):
        self.a=Arena()
        for name in 'Z S L R'.split():setattr(self,name,self.a.put(name))
        self.I=self.P(self.L,self.R);self.B=self.P(self.Z,self.I)
        self.T=self.P(self.C(self.S,self.L),self.R)
    def C(self,a,b):return self.a.put('C',a,b)
    def P(self,a,b):return self.a.put('P',a,b)
    def It(self,a,b):return self.a.put('It',a,b)
    def E(self,a,b):return self.a.put('E',a,b)
    def Imp(self,a,b):return self.a.put('Imp',a,b)
    def V(self,n):return self.a.put('parameter',n)
    def D(self,f):return self.P(self.L,self.P(f,self.R))
    def axiom(self,i,a,b,c):
        C,P,E,Imp,It=self.C,self.P,self.E,self.Imp,self.It
        Z,S,L,R,I,B,T=self.Z,self.S,self.L,self.R,self.I,self.B,self.T
        if i==0:return E(C(C(a,b),c),C(a,C(b,c)))
        if i==1:return E(C(a,I),a)
        if i==2:return E(C(Z,a),Z)
        if i==3:return E(C(L,P(a,b)),a)
        if i==4:return E(C(R,P(a,b)),b)
        if i==5:return E(C(It(a,b),B),a)
        if i==6:return E(C(It(a,b),T),C(b,It(a,b)))
        if i==7:return Imp(E(c,a),Imp(E(c,b),E(a,b)))
        if i==8:return Imp(E(a,b),E(C(a,c),C(b,c)))
        if i==9:return Imp(E(a,b),E(C(c,a),C(c,b)))
        if i==10:return Imp(E(C(L,a),C(L,b)),Imp(E(C(R,a),C(R,b)),E(a,b)))
        if i==11:return Imp(E(C(a,B),b),Imp(E(C(a,T),C(c,a)),E(a,It(b,c))))
        raise ValueError('not an emitted PRA schema')

class Proof(System):
    def __init__(self):
        super().__init__();self.rows=[];self.values=[];self.memo={};self.cart_cache={};self.premises=[]
    def emit(self,row,value):
        if value in self.memo:return self.memo[value]
        assert len(self.rows)<30000
        self.rows.append(row);self.values.append(value);self.memo[value]=len(self.rows)-1
        return len(self.rows)-1
    def ax(self,i,a=None,b=None,c=None):
        a=self.Z if a is None else a;b=self.Z if b is None else b;c=self.Z if c is None else c
        return self.emit(['AX',i,a,b,c],self.axiom(i,a,b,c))
    def premise(self,a,b):
        v=self.E(a,b);j=len(self.premises);self.premises.append(v)
        return self.emit(['PREM',j],v)
    def mp(self,major,minor):
        node=self.a.nodes[self.values[major]]
        assert node[0]=='Imp'and node[1]==self.values[minor]
        return self.emit(['MP',major,minor],node[2])
    def eq(self,p):
        node=self.a.nodes[self.values[p]];assert node[0]=='E';return node[1:]
    def common(self,p,q):
        x,a=self.eq(p);y,b=self.eq(q);assert x==y
        return self.mp(self.mp(self.ax(7,a,b,x),p),q)
    def refl(self,a):
        p=self.ax(1,a);return self.common(p,p)
    def sym(self,p):return self.common(p,self.refl(self.eq(p)[0]))
    def trans(self,p,q):
        a,b=self.eq(p);c,d=self.eq(q);assert b==c,('trans',self.a.nodes[b],self.a.nodes[c])
        if a==b:return q
        if c==d:return p
        return self.common(self.sym(p),q)
    def left(self,p,c):
        a,b=self.eq(p);return self.mp(self.ax(8,a,b,c),p)
    def right(self,c,p):
        a,b=self.eq(p);return self.mp(self.ax(9,a,b,c),p)
    def comp(self,p,q):return self.trans(self.left(p,self.eq(q)[0]),self.right(self.eq(p)[1],q))
    def pair_cong(self,p,q):
        a,b=self.eq(p);c,d=self.eq(q);x,y=self.P(a,c),self.P(b,d)
        l=self.trans(self.trans(self.ax(3,a,c),p),self.sym(self.ax(3,b,d)))
        r=self.trans(self.trans(self.ax(4,a,c),q),self.sym(self.ax(4,b,d)))
        return self.mp(self.mp(self.ax(10,x,y),l),r)
    def eta(self,f):
        a,b=self.C(self.L,f),self.C(self.R,f);x=self.P(a,b)
        return self.mp(self.mp(self.ax(10,x,f),self.ax(3,a,b)),self.ax(4,a,b))
    def distro(self,f,g,h):
        q=self.C(self.P(f,g),h)
        l=self.trans(self.sym(self.ax(0,self.L,self.P(f,g),h)),self.left(self.ax(3,f,g),h))
        r=self.trans(self.sym(self.ax(0,self.R,self.P(f,g),h)),self.left(self.ax(4,f,g),h))
        target=self.P(self.C(f,h),self.C(g,h))
        l=self.trans(l,self.sym(self.ax(3,self.C(f,h),self.C(g,h))))
        r=self.trans(r,self.sym(self.ax(4,self.C(f,h),self.C(g,h))))
        return self.mp(self.mp(self.ax(10,q,target),l),r)
    def cart(self,t):
        if t in self.cart_cache:return self.cart_cache[t]
        node=self.a.nodes[t]
        if node[0]not in('C','P'):out=self.refl(t)
        else:
            op,a,b=node;pa,pb=self.cart(a),self.cart(b)
            out=self.comp(pa,pb)if op=='C'else self.pair_cong(pa,pb)
            current=self.eq(out)[1];op,a,b=self.a.nodes[current];rewrite=None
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
                if an[0]=='C'and bn[0]=='C'and an[1]==self.L and bn[1]==self.R and an[2]==bn[2]:rewrite=self.eta(an[2])
            if rewrite is not None:
                assert self.eq(rewrite)[0]==current
                out=self.trans(out,self.trans(rewrite,self.cart(self.eq(rewrite)[1])))
        self.cart_cache[t]=out;return out
    def prove(self,a,b):
        x,y=self.cart(a),self.cart(b)
        assert self.eq(x)[1]==self.eq(y)[1],('different cartesian normal forms',self.a.nodes[self.eq(x)[1]],self.a.nodes[self.eq(y)[1]])
        return self.trans(x,self.sym(y))
    def transport(self,p,a,b):
        x,y=self.eq(p);return self.trans(self.prove(a,x),self.trans(p,self.prove(y,b)))
    def unique(self,base,step,f,g,h):
        assert self.eq(base)==(self.C(f,self.B),g)
        assert self.eq(step)==(self.C(f,self.T),self.C(h,f))
        return self.mp(self.mp(self.ax(11,f,g,h),base),step)
    def save(self,path,facts,definitions):
        cert={'format':'pra12-uniform-AX-MP-v1','nodes':self.a.nodes,'proof':self.rows,
              'premises':self.premises,'conclusions':{k:{'line':v,'formula':self.values[v]}for k,v in facts.items()},
              'definitions':definitions,'axiom_schemas':12,'extra_axioms':[],
              'scope':'Uniform ground-term schema. PREM rows, if any, are exactly the declared derived-rule premises, not production axioms.'}
        path.write_text(json.dumps(cert,separators=(',',':'))+'\n')
        return {'file':path.name,'proof_rows':len(self.rows),'nodes':len(self.a.nodes),'bytes':path.stat().st_size,'premises':len(self.premises),'conclusions':list(facts)}

def recursion_definitions():
    p=Proof();C,P,Z,S,L,R,I=p.C,p.P,p.Z,p.S,p.L,p.R,p.I
    g,h=p.V('g'),p.V('h');rr=C(R,R);lr=C(L,R)
    init=P(Z,P(g,I));advance=P(C(S,L),P(h,rr));state=p.It(init,advance)
    index=C(L,state);parameter=C(rr,state);result=C(lr,state)
    base=p.ax(5,init,advance);step=p.ax(6,init,advance)
    ibase=p.transport(p.right(L,base),C(index,p.B),Z)
    istep=p.transport(p.right(L,step),C(index,p.T),C(S,index))
    i1=p.unique(ibase,istep,index,Z,S)
    i2=p.unique(p.prove(C(L,p.B),Z),p.prove(C(L,p.T),C(S,L)),L,Z,S)
    indexproof=p.trans(i1,p.sym(i2))
    pbase=p.transport(p.right(rr,base),C(parameter,p.B),I)
    pstep=p.transport(p.right(rr,step),C(parameter,p.T),C(I,parameter))
    p1=p.unique(pbase,pstep,parameter,I,I)
    p2=p.unique(p.prove(C(R,p.B),I),p.prove(C(R,p.T),C(I,R)),R,I,I)
    parameterproof=p.trans(p1,p.sym(p2))
    reconstruct=p.prove(state,P(index,P(result,parameter)))
    stateproof=p.trans(reconstruct,p.pair_cong(indexproof,p.pair_cong(p.refl(result),parameterproof)))
    assert p.eq(stateproof)==(state,p.D(result))
    recbase=p.transport(p.right(lr,base),C(result,p.B),g)
    recstep=p.transport(p.right(lr,step),C(result,p.T),C(h,state))
    recstep=p.trans(recstep,p.right(h,stateproof))
    assert p.eq(recstep)==(C(result,p.T),C(h,p.D(result)))
    defs={'g':g,'h':h,'init':init,'advance':advance,'state':state,'ordinary_recursion_result':result}
    facts={'index_preserved':indexproof,'parameter_preserved':parameterproof,'state_reconstruction':stateproof,'ordinary_recursion_base':recbase,'ordinary_recursion_step':recstep}
    return p,facts,defs

def goodstein_rule():
    p=Proof();C,P,Z,S,L,R,I=p.C,p.P,p.Z,p.S,p.L,p.R,p.I
    f,g,w=p.V('F'),p.V('G'),p.V('W')
    p0=p.premise(C(f,p.B),C(g,p.B));p1=p.premise(C(f,p.T),C(w,p.D(f)));p2=p.premise(C(w,p.D(g)),C(g,p.T))
    b=C(g,p.B);init=P(Z,P(b,I));advance=P(C(S,L),P(w,C(R,R)));fp,gp=p.D(f),p.D(g)
    fb=p.transport(p.pair_cong(p.refl(Z),p.pair_cong(p0,p.refl(I))),C(fp,p.B),init)
    fs=p.transport(p.pair_cong(p.refl(C(S,L)),p.pair_cong(p1,p.refl(R))),C(fp,p.T),C(advance,fp))
    gb=p.prove(C(gp,p.B),init)
    gs=p.transport(p.pair_cong(p.refl(C(S,L)),p.pair_cong(p.sym(p2),p.refl(R))),C(gp,p.T),C(advance,gp))
    both=p.trans(p.unique(fb,fs,fp,init,advance),p.sym(p.unique(gb,gs,gp,init,advance)))
    result=p.transport(p.right(C(L,R),both),f,g)
    return p,{'ordinary_goodstein_conclusion':result},{'F':f,'G':g,'W':w,'init':init,'advance':advance}

if __name__=='__main__':
    out=[]
    for file,build in [('pra12-recursion-calibration.json',recursion_definitions),('pra12-goodstein-calibration.json',goodstein_rule)]:
        p,f,d=build();out.append(p.save(Path(__file__).with_name(file),f,d))
    print(json.dumps(out,indent=2))
