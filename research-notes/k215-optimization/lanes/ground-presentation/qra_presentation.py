"""Finite QRA/K presentation. These are algebra terms, not a TM encoding.
Primitive operations: plus, neg, seq, conv. Fixed constants: identity,p0,p1,m.
All equations are universally closed. A nontrivial model requires zero != top.
"""
import json
from pathlib import Path

def atom(a): return ('atom',a)
def plus(a,b): return ('plus',a,b)
def neg(a): return a[1] if a[0]=='neg' else ('neg',a)
def seq(a,b): return ('seq',a,b)
def conv(a): return ('conv',a)
def meet(a,b): return neg(plus(neg(a),neg(b)))
x,y,z,r=map(atom,['x','y','z','r'])
i,p0,p1,m=map(atom,['identity','p0','p1','m'])
top=plus(i,neg(i)); zero=neg(top)

def seed_relation(q,m,u):
    """Complement is relative to u. Inputs q and m must lie below u."""
    c=lambda a: meet(u,neg(a))
    s=c(seq(conv(m),c(m)))
    req=plus(c(seq(q,u)),seq(q,m))
    bad=plus(meet(m,c(seq(conv(q),u))),meet(seq(s,m),c(req)))
    good=c(seq(u,bad))
    return seq(meet(req,good),u)

# Joint domain ensures each p0-fiber consists of genuine pair codes.
dom=lambda p: meet(i,seq(p,conv(p)))
d=meet(dom(p0),dom(p1))
e=seq(seq(seq(d,p0),conv(p0)),d)
mlift=meet(e,seq(seq(p1,m),conv(p1)))
rlift=meet(e,seq(r,conv(p1)))
k=seed_relation(rlift,mlift,e)

axioms=[
 ('plus_comm',plus(x,y),plus(y,x)),
 ('plus_assoc',plus(x,plus(y,z)),plus(plus(x,y),z)),
 ('huntington',plus(neg(plus(neg(x),neg(y))),neg(plus(neg(x),y))),x),
 ('seq_assoc',seq(x,seq(y,z)),seq(seq(x,y),z)),
 ('seq_plus',seq(plus(x,y),z),plus(seq(x,z),seq(y,z))),
 ('seq_identity',seq(x,i),x),
 ('conv_invol',conv(conv(x)),x),
 ('conv_plus',conv(plus(x,y)),plus(conv(x),conv(y))),
 ('conv_seq',conv(seq(x,y)),seq(conv(y),conv(x))),
 ('tarski',plus(seq(conv(x),neg(seq(x,y))),neg(y)),neg(y)),
 ('p0_functional',plus(seq(conv(p0),p0),i),i),
 ('p1_functional',plus(seq(conv(p1),p1),i),i),
 ('pair_coverage',seq(conv(p0),p1),top),
 ('irreflexivity',meet(m,i),zero),
 ('parameterized_K',k,e),
]

def subterms(t):
    yield t
    if t[0]!='atom':
        for c in t[1:]: yield from subterms(c)

def metrics(terms):
    expanded=[s for t in terms for s in subterms(t)]
    unique=set(expanded)
    return dict(expanded_operator_occurrences=sum(t[0]!='atom' for t in expanded),
                unique_operator_subterms=sum(t[0]!='atom' for t in unique),
                unique_atoms=sorted(t[1] for t in unique if t[0]=='atom'))

if __name__=='__main__':
    output={'status':'ALGEBRAIC_CANDIDATE_NOT_FORMALIZED_OR_COMPILED',
      'equation_schemas':len(axioms),'primitive_operations':['plus/2','neg/1','seq/2','conv/1'],
      'fixed_constants':['identity','p0','p1','m'],'all_rules':metrics([t for _,a,b in axioms for t in (a,b)]),
      'parameterized_K':metrics([k,e]),'nontriviality_goal': 'zero = top',
      'machine_states':None,'axioms':axioms}
    Path(__file__).with_name('qra-presentation.json').write_text(json.dumps(output,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({key:val for key,val in output.items() if key!='axioms'}))
