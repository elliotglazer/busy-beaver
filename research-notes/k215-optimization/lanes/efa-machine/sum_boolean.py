"""Proof-producing finite Boolean case analysis in the frozen20-schema algebra.
Uses Goodstein to derive zero/successor case analysis, never assumes induction
or a Boolean truth oracle as an axiom. A false identity fails normalization.
"""
from pathlib import Path
import json
from sum_symbolic import Proof

class BooleanProof(Proof):
    def __init__(self):
        super().__init__();self.one=self.C(self.S,self.Z)
        self.N=self.C(self.SUB,self.P(self.one,self.I));self.bool_cache={}
    def neg(self,x):return self.C(self.N,x)
    def band(self,x,y):return self.C(self.SUB,self.P(x,self.neg(y)))
    def bimp(self,x,y):return self.neg(self.C(self.SUB,self.P(x,y)))
    def projection(self,i):
        out=self.L
        for _ in range(i):out=self.C(out,self.R)
        return out
    def boolean(self,i):return self.neg(self.projection(i))
    def cases(self,f,g,base,step):
        assert self.eq(base)==(self.C(f,self.B),self.C(g,self.B))
        assert self.eq(step)==(self.C(f,self.T),self.C(g,self.T))
        # Erase previous-value coordinate from (n,(v,param)).
        erase=self.P(self.L,self.C(self.R,self.R))
        w=self.C(self.C(f,self.T),erase)
        first=self.prove(self.C(f,self.T),self.C(w,self.D(f)))
        second=self.trans(self.prove(self.C(w,self.D(g)),self.C(f,self.T)),step)
        return self.mp(self.mp(self.mp(self.ax(19,f,g,w),base),first),second)
    def truth_identity(self,f,g,variables):
        key=(f,g,variables)
        if key in self.bool_cache:return self.bool_cache[key]
        if variables==0:out=self.prove(f,g)
        else:
            bf,bg=self.normalize(self.C(f,self.B)),self.normalize(self.C(g,self.B))
            base=self.trans(bf,self.trans(self.truth_identity(self.eq(bf)[1],self.eq(bg)[1],variables-1),self.sym(bg)))
            positive=self.P(self.one,self.I)
            pf,pg=self.normalize(self.C(f,positive)),self.normalize(self.C(g,positive))
            positiveproof=self.trans(pf,self.trans(self.truth_identity(self.eq(pf)[1],self.eq(pg)[1],variables-1),self.sym(pg)))
            step=self.trans(self.prove(self.C(f,self.T),self.C(self.C(f,positive),self.R)),
                 self.trans(self.left(positiveproof,self.R),
                   self.prove(self.C(self.C(g,positive),self.R),self.C(g,self.T))))
            out=self.cases(f,g,base,step)
        self.bool_cache[key]=out;return out


def main():
    p=BooleanProof();a,b,c=[p.boolean(i) for i in range(3)]
    lhs=p.band(p.band(a,p.bimp(b,c)),p.neg(c))
    rhs=p.band(p.band(a,p.neg(b)),p.neg(c))
    result=p.truth_identity(lhs,rhs,3)
    # A second identity is exactly the Boolean equation used by modus ponens.
    mp_lhs=p.band(a,p.bimp(a,b));mp_rhs=p.band(a,b)
    mp_result=p.truth_identity(mp_lhs,mp_rhs,2)
    cert={'format':'efa-sum-symbolic-AX-MP-v1','nodes':p.a.nodes,'proof':p.rows,
          'conclusions':{
            'internal_induction_step_boolean':{'line':result,'formula':p.values[result]},
            'modus_ponens_boolean':{'line':mp_result,'formula':p.values[mp_result]}},
          'schemas':20,'extra_axioms':[],
          'scope':'Boolean proof fragments derived by zero/successor cases; no EFA induction assumption'}
    here=Path(__file__).parent
    (here/'sum-boolean-fragments.json').write_text(json.dumps(cert,separators=(',',':'))+'\n')
    print(json.dumps({'nodes':len(p.a.nodes),'proof_lines':len(p.rows),'facts':list(cert['conclusions'])}))

if __name__=='__main__':main()
