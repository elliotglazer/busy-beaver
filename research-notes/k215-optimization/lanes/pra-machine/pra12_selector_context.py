"""Selector transport through any supplied PR source context, with parameters.
The supplied context is traversed for congruence only. No evaluation, equality
reflection or unspecified substitution theorem is used.
"""
from pathlib import Path
import json
from pra12_boolean import SourceProof,COND,Z
from pra12_compiler import App,Var,Succ,substitute
from pra12_equality_guard import GuardCompiler
import pra12_equations as source


def selector_context(f,m):
    assert type(m)is int and m>=1
    source.term(f,m)
    k=m+2;p=SourceProof(k)
    def ctx(arguments,arity):
        def walk(t):
            if t[0]=='var':return arguments[t[1]]
            fn,xs=t[1:]
            return p.add(('CONG',arity,fn,tuple(walk(x)for x in xs)))
        return walk(f)
    def base(u,v,arity):
        rec=p.add(('REC0',arity,COND,(u,v)))
        definition=p.add(('DEF',arity,COND[1],(u,v)))
        return p.trans(rec,definition)
    def step(n,u,v,arity):
        rec=p.add(('RECS',arity,COND,n,(u,v)))
        args=(n,App(COND,n,u,v),u,v)
        definition=p.add(('DEF',arity,COND[2],args))
        return p.trans(rec,definition)
    t,u,v=Var(0),Var(1),Var(2)
    params=tuple(Var(i)for i in range(3,k))
    fu,fv=substitute(f,(u,*params)),substitute(f,(v,*params))
    left=substitute(f,(App(COND,t,u,v),*params))
    right=App(COND,t,fu,fv)
    # The base context drops t, retaining u,v and all supplied parameters.
    bu,bv=Var(0),Var(1);bp=tuple(Var(i)for i in range(2,k-1))
    bfu,bfv=substitute(f,(bu,*bp)),substitute(f,(bv,*bp))
    lb=ctx((base(bu,bv,k-1),*(p.refl(x,k-1)for x in bp)),k-1)
    rb=base(bfu,bfv,k-1)
    premise0=p.trans(lb,p.sym(rb))
    ls=ctx((step(t,u,v,k),*(p.refl(x,k)for x in params)),k)
    rs=step(t,fu,fv,k)
    # Common update is F(v,parameters), independent of the old recursive value.
    update=substitute(fv,(Var(0),*(Var(i)for i in range(2,k+1))))
    out=p.add(('GOODSTEIN',k,left,right,update,premise0,ls,p.sym(rs)))
    assert p.values[out]==(k,left,right)
    return p,out,{'supplied_context':f,'context_arity':m,'source_context':k,'left':left,'right':right,'endpoint_source_line':out}


if __name__=='__main__':
    # F(y,a)=COND(a,y,S(y)); the parameter controls the context's branch.
    f=App(COND,Var(1),Var(0),App(Succ,Var(0)))
    p,end,d=selector_context(f,2)
    # These are source checks of additional shapes, not extra kernel claims.
    for term,m in ((Var(0),1),(App(Succ,Var(0)),1),(Var(1),2)):
        proof,endpoint,_=selector_context(term,m);source.check(proof.rows)
    try:selector_context(Var(2),2)
    except (AssertionError,IndexError):pass
    else:raise AssertionError('out-of-context parameter accepted')
    target=GuardCompiler();proofs=target.compile(p.rows)
    d.update(source_rows=p.rows,source_equations=p.values)
    root=Path(__file__).parent;result=target.save(root/'pra12-selector-context.json',{'parameter_selector_transport':proofs[end]},d)
    result.update(source_rows=len(p.rows),scope='Uniform source-context producer; checked instance has a parameter-controlled selector. No premises and no evaluation of supplied F.')
    (root/'pra12-selector-context-report.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
