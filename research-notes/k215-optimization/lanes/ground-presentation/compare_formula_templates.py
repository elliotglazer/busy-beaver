"""Structural template comparison; not compiled program or state comparison."""
import json
from pathlib import Path
import qra_presentation as A
import cost_equational_search as C

def atom(s):return ('atom',s)
def I(a,b):return ('I',a,b)
def M(a,b):return ('M',a,b)
def Q(a,b):return ('Q',a,b)
def E(a,b):return ('E',a,b)
a,b,c,u=map(atom,'abcu'); F=atom('F')
def N(a):return I(a,F)
def X(a,b):return N(Q(a,N(b)))
rho1=X(a,E(a,b))
rho2=I(Q(a,I(b,c)),I(Q(a,b),Q(a,c)))
rho3=I(E(a,b),I(M(c,a),M(c,b)))
rho4=I(Q(a,Q(b,c)),Q(b,Q(a,c)))
rho5=I(E(c,a),I(M(c,b),M(a,b)))
rho6=I(X(a,Q(a,b)),b)
G=I(E(c,a),I(E(c,b),Q(M(a,b),E(a,b))))
rho8=I(I(I(c,u),a),I(I(a,c),I(b,c)))
def req(b,k,m):
    inner=I(m,N(M(b,k)))
    return Q(b,I(m,N(Q(b,inner))))
def clos(a,b,k,m):
    subset=Q(k,I(M(k,a),M(k,b)))
    allsub=Q(a,I(subset,req(b,k,m)))
    hasinput=N(Q(a,I(m,N(allsub))))
    return Q(b,I(M(b,k),hasinput))
nks=Q(c,I(clos(a,b,c,c),N(req(b,c,c))))
bundle=N(I(I(M(a,b),Q(c,M(a,b))),nks))
forms=[rho1,rho2,rho3,rho4,rho5,rho6,G,rho8,bundle]
from collections import Counter

def cost(terms,tags,offset):
    allterms=[x for t in terms for x in A.subterms(t)]
    d={}
    for scope,xs in [('expanded',allterms),('shared',set(allterms))]:
        cnt=Counter(x[0] for x in xs if x[0]!='atom')
        d[scope]={'operator_counts':dict(cnt),'operator_total':sum(cnt.values()),
                  'pairing_calls':sum(n for op,n in cnt.items() if op not in ('neg','conv')),
                  'doublings':2*sum(cnt.values()),
                  'tag_successors':sum(n*(offset+tags[op]) for op,n in cnt.items())}
    return d
result={
  'scope':'Exact syntactic templates, no register allocation, sharing schedule, source primitive expansion or machine cost.',
  'K215_nine_axiom_templates':cost(forms,{'I':0,'M':1,'Q':2,'E':3},0),
  'QRA_15_equation_templates':cost([t for _,l,r in C.rules_with(C.k1,C.e1) for t in (l,r)],{'plus':0,'neg':1,'seq':2,'conv':3},4),
  'not_counted':['K215 MP and GEN search mechanism','QRA six-way context application loop','QRA proof-list decoding and equality test','storage, copying and register-scheduling costs','baseline specialized instruction sharing'],
  'K215_baseline_source':'KCode222.lean and Code254.lean at c9dc79323429112c698100f3226a6e4d56c8b782'}
Path(__file__).with_name('formula-template-comparison.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result))

