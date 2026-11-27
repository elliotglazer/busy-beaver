"""Independent source-rule, endpoint and twelve-schema replay for the example.
Does not import the proof generator or either compiler.
"""
from pathlib import Path
import json,hashlib,copy
from check_pra12_calibration import Check
import pra12_equations as src

def freeze(x):return tuple(freeze(t)for t in x)if isinstance(x,list)else x

def expected_rows():
    v=lambda i:('var',i);a=src.app;s=('succ',);z=('zero',0)
    h=('comp',3,s,(('proj',3,1),));count=('rec',('zero',1),h);x,y=v(0),v(1);f=a(count,x,y);args=(x,f,y)
    return[('REC0',1,count,(x,)),('DEF',1,('zero',1),(x,)),('TRANS',0,1),
      ('RECS',2,count,x,(y,)),('DEF',2,h,args),('DEF',2,('proj',3,1),args),
      ('CONG',2,s,(5,)),('TRANS',4,6),('TRANS',3,7),('REFL',2,a(s,x)),
      ('GOODSTEIN',2,f,x,a(s,v(1)),2,8,9),('SUBST',10,1,(x,a(z)))]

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
        assert d['induction_source_line']==10 and d['unary_source_line']==11 and self.cert['premises']==[]
        expected={f'source_line_{i}':E(term(a,k),term(b,k))for i,(k,a,b)in enumerate(equations)}
        F,G=self.put('parameter','F_context'),self.put('parameter','G_context')
        q=[projection(4,i)for i in range(4)];tail=q[1:]
        expected.update(context4_base=E(pack([Z]+[projection(3,i)for i in range(3)]),P(Z,I)),
          context4_step=E(pack([C(S,q[0])]+tail),P(C(S,L),R)),
          context4_update_F=E(pack([q[0],F]+tail),P(L,P(F,R))),
          context4_update_G=E(pack([q[0],G]+tail),P(L,P(G,R))))
        return expected,[]

def main():
    root=Path(__file__).parent;path=root/'pra12-goodstein-parameter.json';cert=json.loads(path.read_text());result=EquationCheck(cert).verify(None)
    bad=copy.deepcopy(cert);bad['conclusions']['source_line_10']['formula']=bad['conclusions']['source_line_0']['formula']
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('wrong induction endpoint accepted')
    negatives=0;valid=expected_rows()
    changes=[('GOODSTEIN',2,valid[10][2],valid[10][3],src.zero(),2,8,9),
             ('GOODSTEIN',3,*valid[10][2:]),
             (*valid[10][:-1],99)]
    for changed in changes:
        bad=valid[:10]+[changed]
        try:src.check(bad)
        except (AssertionError,IndexError):negatives+=1
        else:raise AssertionError('malformed induction source accepted')
    bad=copy.deepcopy(cert);bad['proof'][0]=['PREM',0]
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('unproved premise accepted')
    # These are integration negative controls, separate from independent replay.
    from pra12_equation_compiler import EquationCompiler
    p=EquationCompiler();_,k,f,g,w,*_=valid[10]
    try:p.goodstein(k,f,g,w,[])
    except AssertionError:pass
    else:raise AssertionError('missing actual premise proofs accepted')
    ref=p.refl(p.Z)
    try:p.goodstein(k,f,g,w,[ref,ref,ref])
    except AssertionError:pass
    else:raise AssertionError('wrong actual premise proofs accepted')
    result.update(status='PASS_INDEPENDENT_GOODSTEIN_ADAPTER',certificate_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),source_lines=12,source_induction_line=10,source_negative_controls=negatives,wrong_induction_endpoint_rejected=True,unproved_premise_row_rejected=True,missing_actual_premises_rejected=True,wrong_actual_premises_rejected=True,scope='Exact source induction and all compiled equations checked independently; four context-4 tuple equations also checked. First-order bridge and kernel formalization remain separate.')
    (root/'pra12-goodstein-parameter-check.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
