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
        comp=lambda n,f,*gs:('comp',n,f,tuple(gs))
        proj=lambda n,i:('proj',n,i)
        one=comp(0,succ,zero);nz=('rec',one,('zero',2));pred=('rec',zero,proj(2,0))
        add=('rec',proj(1,0),comp(3,succ,proj(3,1)))
        sub=('rec',proj(1,0),comp(3,pred,proj(3,1)));sgn=comp(1,nz,nz)
        A=lambda x,y:a(add,x,y);D=lambda x,y:a(sub,y,x)
        ss=lambda x:a(succ,x);pr=lambda x:a(pred,x);qsgn=lambda x:a(sgn,x)
        f=lambda x,y:A(x,D(y,x));g=lambda x,y:A(y,D(x,y))
        h=comp(4,add,comp(4,sgn,comp(4,add,comp(4,sub,proj(4,0),proj(4,2)),comp(4,sub,proj(4,0),proj(4,3)))),proj(4,1))
        phi=('rec',('zero',2),h);assert freeze(d['accumulator'])==phi
        x,y,z=v(0),v(1),v(2)
        expected_source={
          'addition_right_zero':(2,A(x,z0),x),
          'addition_right_successor':(2,A(x,ss(y)),ss(A(x,y))),
          'addition_associative':(3,A(A(x,y),z),A(x,A(y,z))),
          'subtraction_successor_pair':(2,a(sub,ss(x),ss(y)),a(sub,x,y)),
          'subtraction_zero_value':(2,a(sub,x,z0),z0),
          'subtraction_diagonal':(2,a(sub,x,x),z0),
          'max_left_shift':(2,f(x,y),A(f(pr(x),pr(y)),qsgn(A(x,y)))),
          'max_right_shift':(2,g(x,y),A(g(pr(x),pr(y)),qsgn(A(x,y)))),
          'left_common_accumulator':(3,A(f(D(y,x),D(z,x)),a(phi,x,y,z)),f(y,z)),
          'right_common_accumulator':(3,A(g(D(y,x),D(z,x)),a(phi,x,y,z)),g(y,z)),
          'literal_max_identity':(2,f(x,y),g(x,y))}
        assert set(d['conclusion_source_lines'])==set(expected_source)
        for name,want in expected_source.items():assert equations[d['conclusion_source_lines'][name]]==want
        return {name:E(term(left,k),term(right,k))for name,(k,left,right)in expected_source.items()},[]

def main():
    root=Path(__file__).parent;path=root/'pra12-max-identity.json';cert=json.loads(path.read_text());result=EquationCheck(cert).verify(None)
    bad=copy.deepcopy(cert);bad['conclusions']['literal_max_identity']['formula']=bad['conclusions']['addition_right_zero']['formula']
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('changed literal max endpoint accepted')
    bad=copy.deepcopy(cert);bad['proof'][0]=['PREM',0]
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('unproved arithmetic premise accepted')
    bad=copy.deepcopy(cert);bad['definitions']['accumulator'][1]=['zero',1]
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('changed accumulator accepted')
    result.update(status='PASS_INDEPENDENT_LITERAL_MAX_IDENTITY',certificate_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),source_lines=len(cert['definitions']['source_rows']),changed_literal_endpoint_rejected=True,unproved_premise_rejected=True,changed_accumulator_rejected=True,scope='Literal two-variable max identity plus actual arithmetic prerequisites, shift equations and common-accumulator invariants. No cancellation, quotient or equality-reflection premise.')
    (root/'pra12-max-identity-check.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
