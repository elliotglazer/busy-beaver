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
        mul=('rec',('zero',1),comp(3,add,proj(3,1),proj(3,2)))
        x,y,w=v(0),v(1),v(2)
        n=lambda t:app(nz,t);m=lambda a,b:app(mul,a,b)
        lines=d['conclusion_source_lines']
        if 'context_arity'in d:
            f=app(cond,v(1),v(0),app(succ,v(0)))
            fa,fb=app(cond,w,x,app(succ,x)),app(cond,w,y,app(succ,y))
            guard=app(eq,x,y)
            target=app(imp_f,guard,app(eq,fa,fb))
            assert d['context_arity']==2 and d['source_context']==3
            assert freeze(d['context'])==f
            assert freeze(d['left'])==m(guard,fa) and freeze(d['right'])==m(guard,fb)
            assert freeze(d['congruence_boolean'])==target
            assert set(lines)=={'context_equality_congruence'}
            assert d['endpoint_source_line']==lines['context_equality_congruence']
            expected_source={'context_equality_congruence':(3,target,o)}
        else:
            expected_source={
                'subtraction_successor_pair':(2,app(sub,app(succ,x),app(succ,y)),app(sub,x,y)),
                'subtraction_diagonal':(2,app(sub,x,x),z),
                'equality_reflexive':(1,app(eq,x,x),o),
                'guarded_product_equality':(3,app(eq,m(n(x),y),m(n(x),w)),app(imp_f,n(x),app(eq,y,w)))}
            assert set(lines)==set(expected_source)
        expected={}
        for name,(k,l,r)in expected_source.items():
            assert equations[lines[name]]==(k,l,r),('wrong equality endpoint',name)
            expected[name]=E(term(l,k),term(r,k))
        return expected,[]


def main():
    import sys
    root=Path(__file__).parent
    name='pra12-equality-congruence'if '--context'in sys.argv else'pra12-equality-prerequisites'
    path=root/(name+'.json');cert=json.loads(path.read_text());result=EquationCheck(cert).verify(None)
    bad=dict(cert);bad['definitions']=dict(cert['definitions'])
    if '--context'in sys.argv:bad['definitions']['context']=['var',0]
    else:
        bad['definitions']['conclusion_source_lines']=dict(cert['definitions']['conclusion_source_lines'])
        bad['definitions']['conclusion_source_lines']['guarded_product_equality']=bad['definitions']['conclusion_source_lines']['equality_reflexive']
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('changed equality statement accepted')
    bad=dict(cert);bad['proof']=list(cert['proof']);bad['proof'][0]=['PREM',0]
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('unproved equality premise accepted')
    result.update(status='PASS_INDEPENDENT_EQUALITY_REPLAY',certificate_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),source_lines=len(cert['definitions']['source_rows']),changed_statement_rejected=True,unproved_premise_rejected=True,scope='Exact literal/Boolean equality endpoints checked using only the twelve schemas; no arithmetic equality reflection.')
    (root/(name+'-check.json')).write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
