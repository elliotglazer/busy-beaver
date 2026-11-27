"""Bounded proof-producing finite Boolean identity constructor.
Every atom i is the actual PR term N(x_i). Truth-table evaluation only rejects
invalid input early; accepted identities still receive ordinary source proofs.
"""
from pathlib import Path
import itertools,json,sys
from pra12_boolean import SourceProof,NZ,AND,OR,IMP,COND,Z,O
from pra12_compiler import Var,App,Succ,substitute
from pra12_equality_guard import GuardCompiler
B=lambda i:('atom',i)
Not=lambda x:('not',x)
And=lambda x,y:('and',x,y)
Or=lambda x,y:('or',x,y)
Imp=lambda x,y:('imp',x,y)
Select=lambda b,x,y:('select',b,x,y)

def translate(t,atoms):
    tag=t[0]
    if tag=='atom':assert len(t)==2 and type(t[1])is int and 0<=t[1]<atoms;return App(NZ,Var(t[1]))
    if tag=='true':assert len(t)==1;return O
    if tag=='false':assert len(t)==1;return Z
    if tag=='not':assert len(t)==2;return App(NZ,translate(t[1],atoms))
    if tag=='select':assert len(t)==4;return App(COND,*(translate(x,atoms)for x in t[1:]))
    assert tag in('and','or','imp')and len(t)==3
    return App({'and':AND,'or':OR,'imp':IMP}[tag],translate(t[1],atoms),translate(t[2],atoms))

def evaluate(t,values):
    tag=t[0]
    if tag=='atom':return values[t[1]]
    if tag=='true':return True
    if tag=='false':return False
    if tag=='not':return not evaluate(t[1],values)
    if tag=='select':return evaluate(t[3],values)if evaluate(t[1],values)else evaluate(t[2],values)
    a,b=evaluate(t[1],values),evaluate(t[2],values)
    return (a and b)if tag=='and'else(a or b)if tag=='or'else((not a)or b)

def prove_identity(left,right,atoms):
    assert type(atoms)is int and 0<=atoms<=4,'bounded constructor supports at most four atoms'
    lt,rt=translate(left,atoms),translate(right,atoms);k=max(2,atoms)
    assert all(evaluate(left,v)==evaluate(right,v)for v in itertools.product((False,True),repeat=atoms)),'not a Boolean identity'
    p=SourceProof(k)
    def cases(l,r,remaining):
        if not remaining:return p.normal_equation(l,r,k)
        i=remaining[0];tail=remaining[1:]
        zsigma=tuple(Z if j==i else Var(j)for j in range(k))
        ssigma=tuple(App(Succ,Var(j))if j==i else Var(j)for j in range(k))
        zp=cases(substitute(l,zsigma),substitute(r,zsigma),tail)
        sp=cases(substitute(l,ssigma),substitute(r,ssigma),tail)
        others=[j for j in range(k)if j!=i]
        ren=tuple(Var(0)if j==i else Var(1+others.index(j))for j in range(k))
        nl,nr=substitute(l,ren),substitute(r,ren)
        zren=tuple(Z if j==i else Var(others.index(j))for j in range(k))
        zproof=p.add(('SUBST',zp,k-1,zren));sproof=p.add(('SUBST',sp,k,ren))
        ns=substitute(nl,(App(Succ,Var(0)),*(Var(j)for j in range(1,k))))
        update=substitute(ns,(Var(0),*(Var(j)for j in range(2,k+1))))
        reflex=p.refl(ns,k)
        g=p.add(('GOODSTEIN',k,nl,nr,update,zproof,reflex,sproof))
        undo=(Var(i),*(Var(j)for j in others))
        out=p.add(('SUBST',g,k,undo))
        assert p.values[out]==(k,l,r)
        return out
    out=cases(lt,rt,tuple(range(atoms)))
    return p,out,{'atoms':atoms,'left_boolean':left,'right_boolean':right,'left':lt,'right':rt,'source_context':k}

def defect_identity():
    p0,d,p,q=(B(i)for i in range(4))
    down=And(p,Not(q));next_d=Or(d,down)
    left=And(p0,And(Not(q),Not(next_d)))
    right=And(And(p0,And(Not(p),Not(d))),Not(q))
    return left,right

if __name__=='__main__':
    left,right=defect_identity();p,end,definitions=prove_identity(left,right,4);root=Path(__file__).parent
    definitions.update(source_rows=p.rows,source_equations=p.values,endpoint_source_line=end)
    source={'proof':p.rows,'equations':p.values,'endpoint':end,'definitions':{k:v for k,v in definitions.items()if k not in('source_rows','source_equations')}}
    (root/'pra12-boolean-defect-source.json').write_text(json.dumps(source,separators=(',',':'))+'\n')
    report={'status':'PASS_SOURCE_BOOLEAN_DEFECT','source_rows':len(p.rows),'source_bytes':(root/'pra12-boolean-defect-source.json').stat().st_size}
    if '--compile' in sys.argv:
        target=GuardCompiler();proofs=target.compile(p.rows)
        report['compiled']=target.save(root/'pra12-boolean-defect.json',{'boolean_defect_recurrence':proofs[end]},definitions)
    (root/'pra12-boolean-defect-report.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
