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
        v=lambda i:('var',i);a=src.app;succ=('succ',);zero=('zero',0);z=a(zero);one=a(succ,z)
        one_f=('comp',0,succ,(zero,));nz=('rec',one_f,('zero',2))
        add=('rec',('proj',1,0),('comp',3,succ,(('proj',3,1),)))
        mul=('rec',('zero',1),('comp',3,add,(('proj',3,1),('proj',3,2))))
        plus=add
        f=a(add,a(mul,v(0),v(0)),v(1));shift=a(plus,v(1),v(0))
        left=a(mul,a(nz,v(0)),src.subst(f,(shift,v(2))))
        right=a(mul,a(nz,v(0)),src.subst(f,(v(1),v(2))))
        assert d['context_arity']==2 and freeze(d['context'])==f and freeze(d['plus'])==plus
        assert freeze(d['left'])==left and freeze(d['right'])==right
        bi,si,ei=(d[x]for x in('base_source_line','successor_source_line','endpoint_source_line'))
        base=(2,src.subst(left,(z,v(0),v(1))),src.subst(right,(z,v(0),v(1))))
        step=(3,src.subst(left,(a(succ,v(0)),v(1),v(2))),src.subst(right,(a(succ,v(0)),v(1),v(2))))
        assert equations[bi]==base and equations[si]==step and equations[ei]==(3,left,right)
        assert rows[ei][0]=='GOODSTEIN'
        templates=[(1,a(nz,z),one),(1,a(nz,a(succ,v(0))),z),(1,a(mul,z,v(0)),z),(1,a(mul,one,v(0)),v(0)),(1,a(plus,v(0),z),v(0))]
        assert [equations[i]for i in d['fixed_arithmetic_source_lines']]==templates
        return {'guarded_shift':E(term(left,3),term(right,3)),
                'zero_case':E(term(base[1],2),term(base[2],2)),
                'successor_case':E(term(step[1],3),term(step[2],3))},[]

def main():
    root=Path(__file__).parent;path=root/'pra12-guarded-shift.json';cert=json.loads(path.read_text());result=EquationCheck(cert).verify(None)
    bad=copy.deepcopy(cert);bad['definitions']['right']=bad['definitions']['left']
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('changed literal right endpoint accepted')
    bad=copy.deepcopy(cert);bad['proof'][0]=['PREM',0]
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('unproved arithmetic premise accepted')
    bad=copy.deepcopy(cert);bad['definitions']['context_arity']=3
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('wrong context arity accepted')
    result.update(status='PASS_INDEPENDENT_LITERAL_GUARDED_SHIFT',certificate_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),source_lines=len(cert['definitions']['source_rows']),changed_literal_endpoint_rejected=True,unproved_premise_rejected=True,wrong_context_rejected=True,scope='Literal guarded shift for F(u,a)=u*u+a, actual arithmetic equations and exact Goodstein case proof. No quotient surrogate or first-order comparison theorem is assumed.')
    (root/'pra12-guarded-shift-check.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
