"""Simultaneous function congruence from actual one-coordinate proofs.
Conjunction absorption is proof bookkeeping, not an added logical inference.
"""
from pathlib import Path
import json
from pra12_max_identity import Arithmetic
from pra12_equality_axioms import equality_context,equality_prerequisites
from pra12_equality_guard import append_source,GuardCompiler
from pra12_boolean_normalization import formula_boolean
from pra12_witness_recurrence import through_context
from pra12_witness_defect import slice_source
from pra12_boolean import NZ,AND,IMP,EQ,ADD,O
from pra12_compiler import App,Var,arity,substitute
import pra12_equations as source
ROOT=Path(__file__).parent
A=lambda a,b:App(AND,a,b)
I=lambda a,b:App(IMP,a,b)
N=lambda a:App(NZ,a)


def freeze(x):return tuple(freeze(y)for y in x)if isinstance(x,list)else x


def mask_lemmas():
    p=Arithmetic();x,y,z=Var(0),Var(1),Var(2)
    definitions={
      'assoc':(3,A(A(x,y),z),A(x,A(y,z)),()),
      'comm':(2,A(x,y),A(y,x),(0,1)),
      'right_one':(2,A(x,O),x,(0,)),
      'diagonal':(2,A(x,x),x,()),
      'imp_diagonal':(2,I(x,x),O,(0,)),
      'extract':(2,A(x,y),A(x,I(x,y)),()),
      'construct':(2,I(x,y),I(x,A(x,y)),()),
      'curry':(3,I(x,I(y,z)),I(A(x,y),z),())}
    lines={}
    for name,(k,l,r,booleans)in definitions.items():
        sigma=tuple(N(Var(i))if i in booleans else Var(i)for i in range(k))
        l,r=substitute(l,sigma),substitute(r,sigma)
        lines[name]=p.two_cases(l,r)if name=='comm'else p.cases(l,r,k)
    return p,lines,definitions


class Masks:
    def __init__(self,p,k):
        self.p,self.k=p,k;self.boolean={}
        q,lines,self.definitions=mask_lemmas();mapping=append_source(p,q.rows)
        self.lines={n:mapping[i]for n,i in lines.items()}
    def register(self,formula):
        from pra12_boolean import booleanize
        term=booleanize(formula)
        if term not in self.boolean:
            actual,line=formula_boolean(self.p,formula,self.k);assert actual==term
            self.boolean[term]=line
        return term
    def inst(self,name,*args):
        p,k=self.p,self.k;ctx,left,right,bs=self.definitions[name]
        assert len(args)==ctx
        proofs=tuple(self.boolean[t]if i in bs else p.refl(t,k)for i,t in enumerate(args))
        sigma=tuple(N(t)if i in bs else t for i,t in enumerate(args))
        actual=p.add(('SUBST',self.lines[name],k,sigma))
        lp,rp=through_context(p,left,proofs,k),through_context(p,right,proofs,k)
        return p.trans(p.sym(lp),p.trans(actual,rp))
    def extract(self,h,c,implication):
        p,k=self.p,self.k
        assert p.values[implication]==(k,I(h,c),O)
        first=self.inst('extract',h,c)
        middle=p.add(('CONG',k,AND,(p.refl(h,k),implication)))
        return p.trans(first,p.trans(middle,self.inst('right_one',h,O)))
    def construct(self,h,c,absorption):
        p,k=self.p,self.k;assert p.values[absorption]==(k,A(h,c),h)
        first=self.inst('construct',h,c)
        middle=p.add(('CONG',k,IMP,(p.refl(h,k),absorption)))
        return p.trans(first,p.trans(middle,self.inst('imp_diagonal',h,O)))
    def compose(self,h,x,c,hx,xc):
        p,k=self.p,self.k
        assert p.values[hx]==(k,A(h,x),h)and p.values[xc]==(k,A(x,c),x)
        first=p.add(('CONG',k,AND,(p.sym(hx),p.refl(c,k))))
        middle=p.add(('CONG',k,AND,(p.refl(h,k),xc)))
        return p.trans(first,p.trans(self.inst('assoc',h,x,c),p.trans(middle,hx)))
    def combine(self,h,a,b,ha,hb):
        p,k=self.p,self.k
        middle=p.add(('CONG',k,AND,(ha,p.refl(b,k))))
        return p.trans(p.sym(self.inst('assoc',h,a,b)),p.trans(middle,hb))
    def tree(self,formulas,offset=0):
        if len(formulas)==1:
            term=self.register(formulas[0]);return(term,formulas[0],offset,None,None)
        left=self.tree(formulas[:1],offset);right=self.tree(formulas[1:],offset+1)
        formula=('and',left[1],right[1]);return(self.register(formula),formula,None,left,right)
    def project(self,tree,index,term):
        p,k=self.p,self.k;h,formula,leaf,left,right=tree
        if leaf is not None:
            assert leaf==index and h==term;return self.inst('diagonal',h,O)
        l,r=left[0],right[0]
        if index==left[2]:
            child=self.project(left,index,term)
            first=self.inst('assoc',l,r,term)
            commute=p.add(('CONG',k,AND,(p.refl(l,k),self.inst('comm',r,term))))
            regroup=p.sym(self.inst('assoc',l,term,r))
            finish=p.add(('CONG',k,AND,(child,p.refl(r,k))))
            return p.trans(first,p.trans(commute,p.trans(regroup,finish)))
        child=self.project(right,index,term)
        return p.trans(self.inst('assoc',l,r,term),p.add(('CONG',k,AND,(p.refl(l,k),child))))
    def uncurry(self,terms,goal):
        p,k=self.p,self.k
        if len(terms)==1:return p.refl(I(terms[0],goal),k)
        child=self.uncurry(terms[1:],goal)
        first=p.add(('CONG',k,IMP,(p.refl(terms[0],k),child)))
        rest=p.values[child][2][2][0]
        # The child's right endpoint is literally IMP(rest_conjunction,goal).
        assert p.values[child][2]==I(rest,goal)
        return p.trans(first,self.inst('curry',terms[0],rest,goal))


def multi_congruence(fn):
    n=arity(fn)
    if n==0:
        from pra12_axiom_wrappers import literal_to_boolean
        from pra12_boolean import booleanize
        p=Arithmetic();term=App(fn);formula=('eq',term,term)
        out=literal_to_boolean(p,1,term,term,p.refl(term,1))
        return p,out,{'function':fn,'arity':0,'source_context':1,'formula':formula,'boolean_formula':booleanize(formula)}
    k=2*n;p=Arithmetic();masks=Masks(p,k)
    xs=tuple(Var(i)for i in range(n));ys=tuple(Var(n+i)for i in range(n))
    eqforms=tuple(('eq',x,y)for x,y in zip(xs,ys));guards=tuple(masks.register(f)for f in eqforms)
    tree=masks.tree(eqforms);h=tree[0]
    start=App(fn,*xs);path=[App(fn,*(ys[:i]+xs[i:]))for i in range(n+1)]
    coordinate=[]
    for i in range(n):
        others=tuple(ys[j]if j<i else xs[j]for j in range(n)if j!=i)
        arguments=tuple(Var(0)if j==i else Var(1+([t for t in range(n)if t!=i].index(j)))for j in range(n))
        q,end,_=equality_context(App(fn,*arguments),n)
        actual=append_source(p,q.rows)[end]
        actual=p.add(('SUBST',actual,k,(xs[i],ys[i],*others)))
        gi=masks.register(('eq',path[i],path[i+1]))
        assert p.values[actual]==(k,I(guards[i],gi),O)
        absorbed=masks.extract(guards[i],gi,actual)
        projection=masks.project(tree,i,guards[i])
        coordinate.append(masks.compose(h,guards[i],gi,projection,absorbed))
    current=coordinate[0];qprev=masks.register(('eq',start,path[1]))
    if n>1:
        cert=json.loads((ROOT/'pra12-equality-transitivity.json').read_text())
        rows=[freeze(r)for r in cert['definitions']['source_rows']]
        tr=append_source(p,rows)[cert['definitions']['conclusion_source_lines']['boolean_equality_transitivity']]
        for i in range(1,n):
            gi=masks.register(('eq',path[i],path[i+1]));qi=masks.register(('eq',start,path[i+1]))
            actual=p.add(('SUBST',tr,k,(start,path[i],path[i+1])))
            uncurried=p.trans(p.sym(masks.inst('curry',qprev,gi,qi)),actual)
            both=masks.register(('and',('eq',start,path[i]),('eq',path[i],path[i+1])))
            reduction=masks.extract(both,qi,uncurried)
            combined=masks.combine(h,qprev,gi,current,coordinate[i])
            current=masks.compose(h,both,qi,combined,reduction);qprev=qi
    final=masks.construct(h,qprev,current)
    curried=masks.uncurry(guards,qprev);out=p.trans(curried,final)
    formula=('eq',start,path[-1])
    for e in reversed(eqforms):formula=('imp',e,formula)
    from pra12_boolean import booleanize
    assert p.values[out]==(k,booleanize(formula),O)
    return p,out,{'function':fn,'arity':n,'source_context':k,'formula':formula,'boolean_formula':booleanize(formula)}


if __name__=='__main__':
    import sys
    if '--replay-source'in sys.argv:
        d=json.loads((ROOT/'pra12-multi-congruence-source.json').read_text())
        rows=[freeze(row)for row in d['source_rows']];end=d['endpoint_source_line']
        assert source.check(rows)==[freeze(e)for e in d['source_equations']]
    else:
        p,end,d=multi_congruence(ADD)
        rows,mapping=slice_source(p.rows,[end]);end=mapping[end]
        d.update(source_rows=rows,source_equations=source.check(rows),endpoint_source_line=end)
    from pra12_compact_compiler import CompactCompiler
    root=Path(__file__).parent;target=CompactCompiler()
    (root/'pra12-multi-congruence-source.json').write_text(json.dumps(d,separators=(',',':'))+'\n')
    report={'status':'PASS_SOURCE_MULTI_CONGRUENCE','source_rows':len(rows)}
    try:proofs=target.compile(rows,[end])
    except AssertionError as error:
        report.update(bounded_compilation='STOPPED: '+str(error),compiled_rows=len(target.rows),compiled_nodes=len(target.a.nodes))
        tb=error.__traceback__
        while tb:
            if tb.tb_frame.f_code.co_name=='compile':report['stopped_source_index']=len(tb.tb_frame.f_locals.get('out',[]))
            tb=tb.tb_next
    else:
        root_proof=target.compact([proofs[end]])[0]
        report['compactions']=target.compactions
        report['compiled']=target.save(root/'pra12-multi-congruence.json',{'simultaneous_function_congruence':root_proof},d)
    (root/'pra12-multi-congruence-report.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
