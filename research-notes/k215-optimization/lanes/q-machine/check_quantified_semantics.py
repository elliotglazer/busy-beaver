"""Bounded independent semantic tests of binder transformations.
These test logical operations in finite structures, not finite models of Q.
"""
from pathlib import Path
import itertools,json,random
import quantified_q as q
rng=random.Random(215)
D=range(3)
def term(t,env):
 tag=t[0]
 if tag=='z':return 0
 if tag=='v':return env(t[1])
 if tag=='s':return (term(t[1],env)+1)%3
 a,b=term(t[1],env),term(t[2],env)
 return (a+b if tag=='p'else a*b)%3
def formula(a,env):
 tag=a[0]
 if tag=='f':return False
 if tag=='e':return term(a[1],env)==term(a[2],env)
 if tag=='i':return not formula(a[1],env)or formula(a[2],env)
 return all(formula(a[1],lambda n,v=v: v if n==0 else env(n-1))for v in D)
terms=[q.Z,q.V(0),q.V(1),q.V(2),q.S(q.V(0)),q.Add(q.V(1),q.S(q.V(2))),q.Mul(q.V(2),q.V(0))]
forms=[q.F]+[q.Eq(t,u)for t,u in itertools.product(terms,repeat=2)]
for _ in range(30):
 a=rng.choice(forms)
 forms.append(q.All(a)if rng.randrange(2)else q.I(a,rng.choice(forms)))
forms=forms[-40:]
cases=0
for values in itertools.product(D,repeat=3):
 env=lambda n,values=values:values[n%3]
 for a in forms:
  for t in terms:
   want=formula(a,lambda n:term(t,env)if n==0 else env(n-1))
   got=formula(q.instantiate(a,t),env)
   assert got==want,(a,t,values);cases+=1
  for k in range(3):
   want=all(formula(a,lambda n,v=v: v if n==k else env(n))for v in D)
   assert formula(q.generalize(a,k),env)==want;cases+=1
  assert formula(q.All(q.shift_formula(a)),env)==formula(a,env);cases+=1
out={'status':'PASS_BOUNDED_BINDER_SEMANTICS','cases':cases,'domain_size':3,'formula_samples':len(forms),'term_samples':len(terms),
 'scope':'Independent finite-structure tests of substitution, named generalization and vacuity. No Q-model or completeness proof claimed.'}
Path(__file__).with_name('quantified-q-semantics-check.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
