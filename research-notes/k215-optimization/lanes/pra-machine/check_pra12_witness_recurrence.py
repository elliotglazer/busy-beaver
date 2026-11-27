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
        expected_source={
            'predicate_booleanity':(2,nn(bit),bit),
            'downstep_booleanity':(2,nn(down),down),
            'persistent_booleanity':(2,nn(persistent),persistent),
            'witness_base':(1,app(witness,z,v(0)),z),
            'witness_step':(2,app(witness,app(succ,n),a),app(cond,down,current,n)),
            'persistent_recurrence':(2,src.subst(persistent,(app(succ,n),a)),app(or_f,persistent,down))}
        lines=d['conclusion_source_lines'];assert set(lines)==set(expected_source)
        expected={}
        for name,(k,l,r)in expected_source.items():
            assert equations[lines[name]]==(k,l,r),('wrong endpoint',name)
            expected[name]=E(term(l,k),term(r,k))
        assert d['endpoint_source_line']==lines['persistent_recurrence']
        return expected,[]


def main():
    root=Path(__file__).parent;path=root/'pra12-witness-recurrence.json';cert=json.loads(path.read_text());result=EquationCheck(cert).verify(None)
    bad=dict(cert);bad['definitions']=dict(cert['definitions']);bad['definitions']['update']=['var',0]
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('changed formula accepted')
    bad=dict(cert);bad['proof']=list(cert['proof']);bad['proof'][0]=['PREM',0]
    try:EquationCheck(bad).verify(None)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('unproved Booleanity premise accepted')
    result.update(status='PASS_INDEPENDENT_WITNESS_RECURRENCE',certificate_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),source_lines=len(cert['definitions']['source_rows']),changed_formula_rejected=True,unproved_premise_rejected=True,scope='Exact witness definition, actual recursion equations, Booleanity and persistent recurrence checked, with no premises. Full generic witness implication is not yet assembled.')
    (root/'pra12-witness-recurrence-check.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
if __name__=='__main__':main()
