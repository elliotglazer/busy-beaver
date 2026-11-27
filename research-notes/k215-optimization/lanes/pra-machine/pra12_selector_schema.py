"""Uniform unary-context transport through the actual PR selector.
F is a metasyntactic ground-term placeholder, not an added theory function or
axiom. Every closed substitution yields a closed zero-premise AX/MP proof.
"""
from pathlib import Path
import json
from pra12_equation_compiler import EquationCompiler
from pra12_boolean import COND

ROOT=Path(__file__).parent

def build():
    p=EquationCompiler();C,P=p.C,p.P;F=p.V('F')
    sel=p.function(COND);base,step=p.recurrence(COND)
    lr,rr=C(p.L,p.R),C(p.R,p.R)
    h=p.function(COND[2])
    assert p.eq(base)==(C(sel,p.B),p.L)
    step=p.transport(step,C(sel,p.T),rr)
    q=P(p.L,P(C(F,lr),C(F,rr)))
    v=P(C(F,p.L),C(F,p.R))
    lhs,rhs=C(F,sel),C(sel,q)
    lhs_base=p.transport(p.right(F,base),C(lhs,p.B),C(F,p.L))
    lhs_step=p.transport(p.right(F,step),C(lhs,p.T),C(F,rr))
    rhs_base=p.prove(C(rhs,p.B),C(C(sel,p.B),v))
    rhs_base=p.trans(rhs_base,p.left(base,v))
    rhs_base=p.trans(rhs_base,p.prove(C(p.L,v),C(F,p.L)))
    rhs_step=p.prove(C(rhs,p.T),C(C(sel,p.T),q))
    rhs_step=p.trans(rhs_step,p.left(step,q))
    rhs_step=p.trans(rhs_step,p.prove(C(rr,q),C(F,rr)))
    update=C(F,h)
    first=p.trans(lhs_base,p.sym(rhs_base))
    second=p.transport(lhs_step,C(lhs,p.T),C(update,p.D(lhs)))
    third=p.transport(p.sym(rhs_step),C(update,p.D(rhs)),C(rhs,p.T))
    out=p.import_goodstein(lhs,rhs,update,[first,second,third])
    return p,{'selector_base':base,'selector_successor':step,'uniform_selector_transport':out},{'F':F,'selector':sel,'transport':q,'left':lhs,'right':rhs}

def instantiate(proof,F):
    """Replay the checked schema with any existing closed unary term node F."""
    assert type(F)is int and 0<=F<len(proof.a.nodes)
    pending=[F];seen=set()
    while pending:
        i=pending.pop()
        if i in seen:continue
        seen.add(i);op,*xs=proof.a.nodes[i]
        assert op in('Z','S','L','R','C','P','It'),'closed term input required'
        if op in('C','P','It'):pending.extend(xs)
    cert=json.loads((ROOT/'pra12-selector-schema.json').read_text())
    assert cert['premises']==[] and cert['axiom_schemas']==12 and cert['extra_axioms']==[]
    mapped={};lines={}
    for i,(op,*args)in enumerate(cert['nodes']):
        if op=='parameter':assert args==['F'];node=F
        elif op in('Z','S','L','R'):node=getattr(proof,op)
        else:node=proof.a.put(op,*(mapped[a]for a in args))
        mapped[i]=node
    for i,row in enumerate(cert['proof']):
        assert row[0]in('AX','MP')
        lines[i]=proof.ax(row[1],*(mapped[x]for x in row[2:]))if row[0]=='AX'else proof.mp(lines[row[1]],lines[row[2]])
    claim=cert['conclusions']['uniform_selector_transport']
    out=lines[claim['line']];assert proof.values[out]==mapped[claim['formula']]
    return out

if __name__=='__main__':
    p,f,d=build();result=p.save(ROOT/'pra12-selector-schema.json',f,d)
    result['scope']='Uniform metasyntactic F schema, zero premises. Closed term substitution replays only the twelve schemas and MP.'
    (ROOT/'pra12-selector-schema-report.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
