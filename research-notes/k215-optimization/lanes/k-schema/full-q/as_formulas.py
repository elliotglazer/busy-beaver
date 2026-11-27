"""Small exact AST counts for full first-order adjunctive set theory variants."""
from pathlib import Path
from collections import Counter
import json,itertools
HERE=Path(__file__).resolve().parent
F=('F',)
def I(a,b):return ('I',a,b)
def Q(v,p):return ('Q',v,p)
def N(p):return I(p,F)
def Ex(v,p):return N(Q(v,N(p)))
def And(p,q):return N(I(p,N(q)))
def Or(p,q):return I(N(p),q)
def Iff(p,q):return And(I(p,q),I(q,p))
def R(container,element):return ('R',container,element)
def E(x,y):return ('E',x,y)
def Ec(x,y):return Q(0,Iff(R(x,0),R(y,0)))
# 0=a,1=b,2=c,3=d,4=e. Ec's local0 does not capture its free3,1.
def forall(vs,p):
 for v in reversed(vs):p=Q(v,p)
 return p
empty=Ex(2,Q(3,N(R(2,3))))
irr=Q(0,N(R(0,0)))
def formulas(eq):
 matrix=Iff(R(2,3),Or(R(0,3),eq(3,1)))
 adj=Q(0,Q(1,Ex(2,Q(3,matrix))))
 reset=Q(0,Q(1,Ex(2,Q(3,Iff(R(2,3),And(N(R(0,1)),Or(R(0,3),eq(3,1))))))))
 merged=Ex(4,Q(0,Q(1,Ex(2,Q(3,And(N(R(4,3)),matrix))))))
 return {'separate':And(empty,adj),'reset':reset,'merged5':merged}
def count(t):
 c=Counter();seen=set();labels=set()
 def go(x):
  c[x[0]]+=1;seen.add(x)
  if x[0]=='I':go(x[1]);go(x[2])
  elif x[0]=='Q':labels.add(x[1]);go(x[2])
  elif x[0] in('R','E'):labels.update(x[1:])
 go(t)
 return {'expanded':dict(sorted(c.items())),'total_formula_nodes':sum(c.values()),'unique_formula_nodes':len(seen),'variable_labels':sorted(labels)}
def ev(t,env,rel):
 k=t[0]
 if k=='F':return False
 if k=='R':return rel[env[t[1]]][env[t[2]]]
 if k=='E':return env[t[1]]==env[t[2]]
 if k=='I':return not ev(t[1],env,rel) or ev(t[2],env,rel)
 if k=='Q':return all(ev(t[2],dict(env,**{})|{t[1]:a},rel) for a in range(len(rel)))
 raise ValueError(t)
def main():
 result={};asts={}
 for eqname,eq in [('logical_equality',E),('coextensional_equality',Ec)]:
  fs=formulas(eq)
  for name,f in fs.items():
   key=eqname+'_'+name;asts[key]=f;result[key]=count(f)
   result[key+'_with_irreflexivity']=count(And(irr,f))
 # Direct small finite truth checks support, but do not replace, the proof.
 cases=0
 fs=formulas(E)
 for n in(1,2,3):
  for mask in range(1<<(n*n)):
   rel=[[bool(mask&(1<<(i*n+j)))for j in range(n)]for i in range(n)]
   values=[ev(f,{},rel)for f in fs.values()]
   assert len(set(values))==1
   cases+=1
 # Plain AS with row-only co-membership equality has a two-element model.
 rel=[[False,False],[True,True]] # R(container,element)
 roweq=lambda x,y:all(not rel[z][x] or rel[z][y]for z in range(2))
 assert all(roweq(x,y)for x,y in itertools.product(range(2),repeat=2))
 assert any(all(not rel[e][d]for d in range(2))for e in range(2))
 for a,b in itertools.product(range(2),repeat=2):
  assert any(all(rel[c][d]==(rel[a][d]or roweq(d,b))for d in range(2))for c in range(2))
 assert rel[0][0]!=rel[1][0]
 out={'primitive_conventions':{'I':'implication','Q':'universal quantifier','F':'falsity placeholder; native alias R(0,0) requires separate global irreflexivity','R':'container first, element second'},'metrics':result,'finite_logical_equality_equivalence_cases':cases,'row_only_countermodel_checked':True,'scope':'Full quantified formulas and exact AST counts only; no emitter or machine allocation; finite truth checks are not the equivalence proof.'}
 (HERE/'as-formulas.json').write_text(json.dumps(asts,separators=(',',':'))+'\n')
 (HERE/'as-formula-counts.json').write_text(json.dumps(out,indent=2)+'\n')
 print(json.dumps(out))
if __name__=='__main__':main()
