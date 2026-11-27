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
        succ=('succ',);zero=('zero',0);z=src.app(zero);one=src.app(succ,z)
        one_f=('comp',0,succ,(zero,));nz=('rec',one_f,('zero',2))
        cond=('rec',('proj',2,0),('proj',4,3));one2=('comp',2,succ,(('zero',2),))
        or_f=('comp',2,cond,(('proj',2,0),('proj',2,1),one2))
        atom=('eq',('var',0),z);formula=('or',atom,('not',atom))
        f=src.app(or_f,src.app(nz,('var',0)),src.app(nz,src.app(nz,('var',0))))
        assert freeze(d['formula'])==formula and freeze(d['boolean_term'])==f
        gs,end=d['induction_source_line'],d['endpoint_source_line']
        assert type(gs)is int and type(end)is int and rows[gs][0]=='GOODSTEIN'
        assert equations[gs]==(2,f,one)and equations[end]==(1,f,one)
        assert rows[end]==('SUBST',gs,1,(('var',0),z))
        return {'excluded_middle_with_dummy':E(term(f,2),term(one,2)),
                'excluded_middle':E(term(f,1),term(one,1))},[]

def main():
    root=Path(__file__).parent;path=root/'pra12-boolean-example.json';cert=json.loads(path.read_text());result=EquationCheck(cert).verify(None)
    bad=copy.deepcopy(cert);bad['definitions']['formula'][0]='and'
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('changed source formula accepted')
    bad=copy.deepcopy(cert);bad['proof'][0]=['PREM',0]
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('unproved premise accepted')
    bad=copy.deepcopy(cert);i=bad['definitions']['induction_source_line'];bad['definitions']['source_rows'][i][4]=['app',['zero',0],[]]
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('wrong Boolean induction update accepted')
    result.update(status='PASS_INDEPENDENT_BOOLEAN_EXAMPLE',certificate_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),source_lines=len(cert['definitions']['source_rows']),changed_formula_rejected=True,unproved_premise_rejected=True,wrong_induction_update_rejected=True,scope='Exact Boolean translation of excluded middle for x=0 proved from the unchanged twelve schemas. Generic equality guards, induction-schema translation and first-order proof reduction remain unimplemented.')
    (root/'pra12-boolean-example-check.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
