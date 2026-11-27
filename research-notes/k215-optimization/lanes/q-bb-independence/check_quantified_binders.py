"""Independent bounded semantic audit of quantified-Q binder operations.
Imports the checker read-only; no Q-lane generator or main entrypoint runs.
"""
from pathlib import Path
import importlib.util,hashlib,json,itertools
H=Path(__file__).resolve().parent
SOURCE=H.parent/'q-machine/quantified_q.py'
spec=importlib.util.spec_from_file_location('q_read_only',SOURCE)
q=importlib.util.module_from_spec(spec);spec.loader.exec_module(q)

def tv(t,env,size):
 op=t[0]
 if op=='z':return 0
 if op=='v':return env(t[1])
 if op=='s':return (tv(t[1],env,size)+1)%size
 x=tv(t[1],env,size);y=tv(t[2],env,size)
 return (x+y)%size if op=='p'else(x*y)%size

def sat(f,env,size):
 op=f[0]
 if op=='f':return False
 if op=='e':return tv(f[1],env,size)==tv(f[2],env,size)
 if op=='i':return not sat(f[1],env,size)or sat(f[2],env,size)
 assert op=='a'
 return all(sat(f[1],lambda n,z=z: z if n==0 else env(n-1),size)for z in range(size))

terms=[q.Z,q.V(0),q.V(1),q.V(2),q.V(5),q.S(q.V(0)),q.Add(q.V(1),q.V(0)),q.Mul(q.V(2),q.S(q.V(0)))]
forms=[q.F]
forms += [q.Eq(x,y)for x,y in itertools.product(terms[:5],repeat=2)]
forms += [q.All(q.Eq(q.V(i),q.V(j)))for i,j in itertools.product(range(4),repeat=2)]
forms += [q.I(q.All(q.Eq(q.V(1),q.V(0))),q.Eq(q.V(i),q.V(j)))for i,j in itertools.product(range(3),repeat=2)]
forms += [q.All(q.All(q.I(q.Eq(q.V(i),q.V(1)),q.Eq(q.V(0),q.V(j)))))for i,j in itertools.product(range(4),repeat=2)]
count={'instantiation':0,'shift':0,'generalization':0,'quantifier_axioms':0,'EFQ':0}
for size in(2,3):
 for pattern in((0,1,0,1,1,0),(1,0,1,0,0,1),(0,0,1,1,0,1),(1,1,0,0,1,0)):
  env=lambda n:pattern[n%len(pattern)]%size
  for f in forms:
   for t in terms:
    value=tv(t,env,size)
    assert sat(q.instantiate(f,t),env,size)==sat(f,lambda n:value if n==0 else env(n-1),size)
    count['instantiation']+=1
   for z in range(size):
    assert sat(q.shift_formula(f),lambda n:z if n==0 else env(n-1),size)==sat(f,env,size)
    count['shift']+=1
   for k in(0,1,2,5):
    wanted=all(sat(f,lambda n,z=z:z if n==k else env(n),size)for z in range(size))
    assert sat(q.generalize(f,k),env,size)==wanted
    count['generalization']+=1
   assert sat(q.infer((4,f),[]),env,size)
   assert sat(q.infer((14,f),[]),env,size)
   count['quantifier_axioms']+=1;count['EFQ']+=1
  for f,g in zip(forms,forms[::-1]):
   assert sat(q.infer((2,f,g),[]),env,size)
   count['quantifier_axioms']+=1
result={'status':'PASS_BOUNDED_INDEPENDENT_BINDER_SEMANTICS','source_sha256':hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
 'cases':count,'total_cases':sum(count.values()),'finite_domains':[2,3],
 'scope':'Finite counterexample search for the exact binder operations, not full first-order soundness/completeness or B correctness.'}
(H/'quantified-binder-review.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
