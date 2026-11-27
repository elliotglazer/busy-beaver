"""Independent source-rule, endpoint and twelve-schema replay for the example.
Does not import the proof generator or either compiler.
"""
from pathlib import Path
import json,hashlib,copy
from check_pra12_calibration import Check
import pra12_equations as src

def freeze(x):return tuple(freeze(t)for t in x)if isinstance(x,list)else x


class EquationCheck(Check):
    def endpoints(self,kind=None):
        Z,S,L,R=(self.put(x)for x in('Z','S','L','R'));C,P,E,It=self.C,self.P,self.E,self.It;I=P(L,R)
        def pack(xs):return Z if not xs else xs[0]if len(xs)==1 else P(xs[0],pack(xs[1:]))
        def projection(n,i):
            if n==1:return I
            if i==0:return L
            if n==2:return R
            return C(projection(n-1,i-1),R)
        def rec(g,h):return C(C(L,R),It(P(Z,P(g,I)),P(C(S,L),P(h,C(R,R)))))
        memo={}
        def function(f):
            if f in memo:return memo[f]
            n=src.arity(f);tag=f[0]
            if tag=='zero':out=Z
            elif tag=='succ':out=S
            elif tag=='proj':out=projection(n,f[2])
            elif tag=='comp':
                out=C(function(f[2]),pack([function(t)for t in f[3]]))
                if n==0:out=C(out,Z)
            else:
                g,h=function(f[1]),function(f[2])
                out=C(rec(g,C(h,P(L,C(L,R)))),P(I,Z))if n==1 else rec(g,h)
            memo[f]=out;return out
        def term(t,k):
            if t[0]=='var':return projection(k,t[1])
            f,args=t[1:]
            return function(f)if not args else C(function(f),pack([term(x,k)for x in args]))
        d=self.cert['definitions'];rows=[freeze(x)for x in d['source_rows']];equations=src.check(rows)
        assert [freeze(x)for x in d['source_equations']]==equations and self.cert['premises']==[]
        app=src.app;v=lambda i:('var',i);succ=('succ',);zero=('zero',0);z=app(zero);o=app(succ,z)
        comp=lambda n,f,*gs:('comp',n,f,tuple(gs));proj=lambda n,i:('proj',n,i)
        one=comp(0,succ,zero);nz=('rec',one,('zero',2));cond=('rec',proj(2,0),proj(4,3))
        pred=('rec',zero,proj(2,0));add=('rec',proj(1,0),comp(3,succ,proj(3,1)))
        sub=('rec',proj(1,0),comp(3,pred,proj(3,1)))
        absolute=comp(2,add,comp(2,sub,proj(2,0),proj(2,1)),comp(2,sub,proj(2,1),proj(2,0)));eq=comp(2,nz,absolute)
        and_f=comp(2,cond,proj(2,0),('zero',2),proj(2,1))
        or_f=comp(2,cond,proj(2,0),proj(2,1),comp(2,succ,('zero',2)))
        imp_f=comp(2,cond,proj(2,0),comp(2,succ,('zero',2)),proj(2,1))
        nn=lambda t:app(nz,app(nz,t));x,y=v(0),v(1);nx,ny=app(nz,x),app(nz,y)
        delta=app(and_f,nx,app(nz,ny));old=app(or_f,nx,ny)
        delta_formula=('and',('eq',x,z),('not',('eq',y,z)))
        old_formula=('or',('eq',x,z),('eq',y,z))
        assert freeze(d['delta_formula'])==delta_formula and freeze(d['old_formula'])==old_formula
        assert freeze(d['delta'])==delta and freeze(d['old'])==old
        assert len(d['booleanity_source_lines'])==2
        assert equations[d['booleanity_source_lines'][0]]==(2,nn(delta),delta)
        assert equations[d['booleanity_source_lines'][1]]==(2,nn(old),old)
        left,right=app(cond,delta,old,delta),app(or_f,old,delta)
        assert equations[d['endpoint_source_line']]==(2,left,right)
        return {'compound_selector_update':E(term(left,2),term(right,2))},[]


def main():
    root=Path(__file__).parent;path=root/'pra12-boolean-instantiation.json';cert=json.loads(path.read_text());result=EquationCheck(cert).verify(None)
    bad=dict(cert);bad['definitions']=dict(cert['definitions']);bad['definitions']['delta_formula']=['false']
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('changed formula accepted')
    bad=dict(cert);bad['proof']=list(cert['proof']);bad['proof'][0]=['PREM',0]
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('unproved Booleanity premise accepted')
    result.update(status='PASS_INDEPENDENT_BOOLEAN_INSTANTIATION',certificate_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),source_lines=len(cert['definitions']['source_rows']),changed_formula_rejected=True,unproved_premise_rejected=True,scope='Exact compound-predicate selector update and supplied closed Booleanity proofs checked. Generic constructor uses substitution and congruence only.')
    (root/'pra12-boolean-instantiation-check.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
