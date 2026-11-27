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
        v=lambda i:('var',i);a=src.app;succ=('succ',);zero=('zero',0);z0=a(zero)
        comp=lambda n,f,*gs:('comp',n,f,tuple(gs));proj=lambda n,i:('proj',n,i)
        one=comp(0,succ,zero);nz=('rec',one,('zero',2));pred=('rec',zero,proj(2,0))
        add=('rec',proj(1,0),comp(3,succ,proj(3,1)))
        sub=('rec',proj(1,0),comp(3,pred,proj(3,1)));sgn=comp(1,nz,nz)
        mul=('rec',('zero',1),comp(3,add,proj(3,1),proj(3,2)))
        absolute=comp(2,add,comp(2,sub,proj(2,0),proj(2,1)),comp(2,sub,proj(2,1),proj(2,0)))
        eq=comp(2,nz,absolute)
        AA=lambda x,y:a(add,x,y);DD=lambda x,y:a(sub,y,x);MM=lambda x,y:a(mul,x,y);NN=lambda x:a(nz,x)
        f=lambda x,y:AA(x,DD(y,x));g=lambda x,y:AA(y,DD(x,y))
        h=comp(4,add,comp(4,sgn,comp(4,add,comp(4,sub,proj(4,0),proj(4,2)),comp(4,sub,proj(4,0),proj(4,3)))),proj(4,1))
        phi=('rec',('zero',2),h);assert freeze(d['max_accumulator'])==phi
        x,y,z=v(0),v(1),v(2);context=AA(MM(x,x),y);F=lambda t:AA(MM(t,t),z)
        left,right=MM(a(eq,x,y),F(x)),MM(a(eq,x,y),F(y))
        assert d['context_arity']==2 and freeze(d['context'])==context
        assert freeze(d['left'])==left and freeze(d['right'])==right
        e=NN(AA(x,y))
        expected_source={
          'literal_max_identity':(2,f(x,y),g(x,y)),
          'addition_commutative':(2,AA(x,y),AA(y,x)),
          'multiplication_left_distributive':(3,MM(AA(x,y),z),AA(MM(x,z),MM(y,z))),
          'multiplication_associative':(3,MM(MM(x,y),z),MM(x,MM(y,z))),
          'zero_sum_absorbs_left':(2,MM(e,NN(x)),e),
          'zero_sum_absorbs_right':(2,MM(e,NN(y)),e),
          'supplied_context_guarded_shift':(3,MM(NN(x),F(AA(y,x))),MM(NN(x),F(y))),
          'literal_equality_guard':(3,left,right)}
        assert set(d['conclusion_source_lines'])==set(expected_source)
        for name,want in expected_source.items():assert equations[d['conclusion_source_lines'][name]]==want
        return {name:E(term(left,k),term(right,k))for name,(k,left,right)in expected_source.items()},[]

def main():
    root=Path(__file__).parent;path=root/'pra12-equality-guard.json';cert=json.loads(path.read_text());result=EquationCheck(cert).verify(None)
    bad=dict(cert);bad['conclusions']=dict(cert['conclusions']);bad['conclusions']['literal_equality_guard']=dict(cert['conclusions']['literal_equality_guard']);bad['conclusions']['literal_equality_guard']['formula']=cert['conclusions']['literal_max_identity']['formula']
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('changed literal equality-guard endpoint accepted')
    bad=dict(cert);bad['proof']=list(cert['proof']);bad['proof'][0]=['PREM',0]
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('unproved arithmetic premise accepted')
    bad=dict(cert);bad['definitions']=dict(cert['definitions']);bad['definitions']['right']=cert['definitions']['left']
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('changed guarded context accepted')
    result.update(status='PASS_INDEPENDENT_LITERAL_EQUALITY_GUARD',certificate_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),source_lines=len(cert['definitions']['source_rows']),changed_literal_endpoint_rejected=True,unproved_premise_rejected=True,changed_guarded_context_rejected=True,scope='Literal Eq(a,b)*F(a)=Eq(a,b)*F(b) for F(u,p)=u*u+p, including actual prerequisite proofs. Uniform source constructor is separate from this checked instance. No reflection or cancellation premise.')
    (root/'pra12-equality-guard-check.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
