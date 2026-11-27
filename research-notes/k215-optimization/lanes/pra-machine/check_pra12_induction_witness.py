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
        def lift(f,m):
            if f[0]=='zero':return ('zero',m)
            assert f[0]=='comp' and f[1]==0
            return comp(m,f[2],*(lift(x,m)for x in f[3]))
        def abstract(t,m):
            if t[0]=='var':return proj(m,t[1])
            f,args=t[1:]
            return comp(m,f,*(abstract(x,m)for x in args))if args else lift(f,m)
        n,a=v(0),v(1);formula=('eq',n,a)
        bit=app(eq,n,a);down=app(and_f,bit,app(nz,app(eq,app(succ,n),a)))
        update=app(cond,src.subst(down,(v(0),v(2))),v(1),v(0))
        witness=('rec',('zero',1),abstract(update,3))
        current=app(witness,n,a);persistent=src.subst(down,(current,a))
        assert d['source_context']==2 and freeze(d['formula'])==formula
        for name,want in {'predicate':bit,'downstep':down,'witness':witness,'update':update,'persistent':persistent}.items():
            assert freeze(d[name])==want,('wrong definition',name)
        nn=lambda t:app(nz,app(nz,t))
        bit0=src.subst(bit,(z,a))
        defect=app(and_f,bit0,app(and_f,app(nz,bit),app(nz,persistent)))
        defect_update=app(and_f,v(1),app(nz,src.subst(bit,(app(succ,v(0)),v(2)))))
        universal=app(imp_f,app(and_f,bit0,app(nz,bit)),persistent)
        for name,want in {'defect':defect,'defect_update':defect_update,'universal_witness':universal}.items():
            assert freeze(d[name])==want,('wrong final definition',name)
        exact=('imp',('and',('eq',z,a),('not',formula)),('and',('eq',current,a),('not',('eq',app(succ,current),a))))
        exact_boolean=app(imp_f,app(and_f,app(nz,a),app(nz,bit)),app(and_f,app(eq,current,a),app(nz,app(eq,app(succ,current),a))))
        assert freeze(d['induction_formula'])==exact
        assert freeze(d['induction_boolean'])==exact_boolean
        lines=d['conclusion_source_lines'];assert set(lines)=={'exact_induction_witness'}
        assert equations[lines['exact_induction_witness']]==(2,exact_boolean,o)
        assert d['endpoint_source_line']==lines['exact_induction_witness']
        return {'exact_induction_witness':E(term(exact_boolean,2),term(o,2))},[]


def main():
    root=Path(__file__).parent;path=root/'pra12-induction-witness.json';cert=json.loads(path.read_text());result=EquationCheck(cert).verify(None)
    bad=dict(cert);bad['definitions']=dict(cert['definitions']);bad['definitions']['induction_formula']=['false']
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('changed formula accepted')
    bad=dict(cert);bad['proof']=list(cert['proof']);bad['proof'][0]=['PREM',0]
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('unproved Booleanity premise accepted')
    # A changed induction update cannot be treated as an unexplained rule.
    bad=dict(cert);bad['definitions']=dict(cert['definitions'])
    changed=[list(row)for row in cert['definitions']['source_rows']]
    idx=max(i for i,row in enumerate(changed)if row[0]=='GOODSTEIN')
    changed[idx][4]=['var',0]
    bad['definitions']['source_rows']=changed
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('altered actual Goodstein update accepted')
    result['altered_goodstein_update_rejected']=True
    result.update(status='PASS_INDEPENDENT_EXACT_INDUCTION_WITNESS',certificate_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),source_lines=len(cert['definitions']['source_rows']),changed_formula_rejected=True,unproved_premise_rejected=True,scope='Exact Booleanization of U_phi checked with literal substitution conversions and no premises. Source constructor is formula-parametric; general first-order extraction remains separate.')
    (root/'pra12-induction-witness-check.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
