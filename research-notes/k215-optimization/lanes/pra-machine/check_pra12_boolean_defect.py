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
        app=src.app;v=lambda i:('var',i);succ=('succ',);zero=('zero',0)
        comp=lambda n,f,*gs:('comp',n,f,tuple(gs));proj=lambda n,i:('proj',n,i)
        one=comp(0,succ,zero);nz=('rec',one,('zero',2));cond=('rec',proj(2,0),proj(4,3))
        and_f=comp(2,cond,proj(2,0),('zero',2),proj(2,1))
        or_f=comp(2,cond,proj(2,0),proj(2,1),comp(2,succ,('zero',2)))
        neg=lambda t:app(nz,t);both=lambda x,y:app(and_f,x,y);either=lambda x,y:app(or_f,x,y)
        p0,prevd,prevp,nextp=(neg(v(i))for i in range(4))
        left=both(p0,both(neg(nextp),neg(either(prevd,both(prevp,neg(nextp))))))
        right=both(both(p0,both(neg(prevp),neg(prevd))),neg(nextp))
        atom=lambda i:('atom',i);bn=lambda x:('not',x);ba=lambda x,y:('and',x,y);bo=lambda x,y:('or',x,y)
        a0,d0,p1,q1=(atom(i)for i in range(4))
        lf=ba(a0,ba(bn(q1),bn(bo(d0,ba(p1,bn(q1))))))
        rf=ba(ba(a0,ba(bn(p1),bn(d0))),bn(q1))
        assert d['atoms']==4 and d['source_context']==4
        assert freeze(d['left_boolean'])==lf and freeze(d['right_boolean'])==rf
        assert freeze(d['left'])==left and freeze(d['right'])==right
        assert equations[d['endpoint_source_line']]==(4,left,right)
        return {'boolean_defect_recurrence':E(term(left,4),term(right,4))},[]

def main():
    root=Path(__file__).parent;path=root/'pra12-boolean-defect.json';cert=json.loads(path.read_text());result=EquationCheck(cert).verify(None)
    bad=dict(cert);bad['definitions']=dict(cert['definitions']);bad['definitions']['right_boolean']=['false']
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('wrong Boolean identity accepted')
    bad=dict(cert);bad['proof']=list(cert['proof']);bad['proof'][0]=['PREM',0]
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('unproved Boolean premise accepted')
    from pra12_boolean_cases import prove_identity
    try:prove_identity(('atom',0),('not',('atom',0)),1)
    except AssertionError:pass
    else:raise AssertionError('false input identity accepted by producer')
    result.update(status='PASS_INDEPENDENT_BOOLEAN_DEFECT',certificate_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),source_lines=len(cert['definitions']['source_rows']),changed_identity_rejected=True,unproved_premise_rejected=True,producer_false_identity_rejected=True,scope='Exact four-Boolean-input defect identity; inputs are N(x_i), without Booleanity assumptions. Fixed identity proof is uniform under term substitution. Whole induction-witness construction remains separate.')
    (root/'pra12-boolean-defect-check.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
