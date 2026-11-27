"""Independent source-rule, endpoint and twelve-schema replay for the example.
Does not import the proof generator or either compiler.
"""
from pathlib import Path
import json,hashlib,copy
from check_pra12_calibration import Check
import pra12_equations as src

def freeze(x):return tuple(freeze(t)for t in x)if isinstance(x,list)else x

def expected_rows():
    v=lambda i:('var',i);a=src.app;s=('succ',);z=('zero',0);q=('proj',2,0)
    f=('comp',2,s,(q,));count=('rec',z,('comp',2,s,(('proj',2,1),)))
    add=('rec',('proj',1,0),('comp',3,s,(('proj',3,1),)))
    one=('comp',0,s,(z,));x,y=v(0),v(1)
    return[('DEF',2,q,(x,y)),('CONG',2,s,(0,)),('DEF',2,f,(x,y)),
      ('TRANS',2,1),('SYM',3),('REFL',2,a(s,x)),('TRANS',5,4),('SYM',6),
      ('SUBST',7,1,(a(z),x)),('DEF',1,('zero',2),(x,x)),('DEF',1,one,()),
      ('CONG',1,one,()),('REC0',1,count,()),('RECS',1,count,x,()),
      ('REC0',2,add,(y,)),('RECS',2,add,x,(y,))]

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
        rows=expected_rows();equations=src.check(rows)
        d=self.cert['definitions'];assert [freeze(x)for x in d['source_rows']]==rows
        assert [freeze(x)for x in d['source_equations']]==equations
        assert d['numeric_example_source_line']==8 and self.cert['premises']==[]
        return {f'source_line_{i}':E(term(a,k),term(b,k))for i,(k,a,b)in enumerate(equations)},[]

def main():
    root=Path(__file__).parent;path=root/'pra12-equation-example.json';cert=json.loads(path.read_text());result=EquationCheck(cert).verify(None)
    bad=copy.deepcopy(cert);bad['conclusions']['source_line_8']['formula']=bad['conclusions']['source_line_0']['formula']
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('wrong compiled endpoint accepted')
    negatives=0
    samples=[expected_rows()[:3]+[('TRANS',0,1)],
             [('SYM',0)],
             [('REFL',1,('var',1))],
             [('CONG',1,('succ',),())],
             [('REFL',2,('var',0)),('SUBST',0,1,(('var',0),))],
             [('DEF',1,('succ',),(('var',0),))]]
    for bad in samples:
        try:src.check(bad)
        except (AssertionError,IndexError):negatives+=1
        else:raise AssertionError('invalid source proof accepted')
    f=('var',0);w=src.successor(('var',0));base=src.zero();step=src.successor(('var',0))
    gs=[('REFL',1,base),('REFL',2,step),('GOODSTEIN',2,f,f,w,0,1,1)]
    assert src.check(gs)[-1]==(2,f,f)
    invalid=gs[:-1]+[('GOODSTEIN',2,f,f,src.zero(),0,1,1)]
    try:src.check(invalid)
    except AssertionError:pass
    else:raise AssertionError('changed Goodstein update accepted')
    result.update(status='PASS_INDEPENDENT_EQUATION_COMPILER_EXAMPLE',certificate_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),source_lines=16,noninduction_rules=8,source_negative_controls=negatives,wrong_compiled_endpoint_rejected=True,goodstein_source_syntax_checked=True,changed_goodstein_update_rejected=True,scope='All sixteen source equations and AX/MP proofs checked. No compiler for Goodstein contexts or first-order proofs is claimed.')
    (root/'pra12-equation-check.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
