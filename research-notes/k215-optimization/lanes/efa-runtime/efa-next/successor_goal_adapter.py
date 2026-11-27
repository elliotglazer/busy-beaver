from pathlib import Path
import sys,json,hashlib
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parents[1];sys.path.insert(0,str(L/'efa-machine'));from sum_symbolic import Proof
class P19(Proof):
 def __init__(self):super().__init__();self.hypotheses=[]
 def ax(self,i,a=None,b=None,c=None):
  if i!=5:return super().ax(i,a,b,c)
  a=self.Z if a is None else a
  l,r=self.C(self.L,a),self.C(self.R,a);q=self.P(l,r)
  return self.mp(self.mp(self.ax(18,q,a),self.ax(3,l,r)),self.ax(4,l,r))
 def hyp(self,f):
  j=len(self.hypotheses);self.hypotheses.append(f);return self.emit(['HYP',j],f)
def equal_norm(p,x,y):
 a=p.cart(x);b=p.cart(y);assert p.eq(a)[1]==p.eq(b)[1];return p.trans(a,p.sym(b))
p=P19();one=p.C(p.S,p.Z);h=p.hyp(p.E(p.Z,one));env=p.P(p.I,p.Z)
step=p.instance(9,env);lk,rk=p.eq(step)
assert lk==p.C(p.ADD,p.P(p.I,one))
# lk=I, rk=S.
l_to_i=p.trans(p.right(p.ADD,p.pair_cong(p.refl(p.I),p.sym(h))),p.ax(8))
r_to_s=p.trans(p.right(p.S,p.ax(8)),p.ax(1,p.S));assert p.eq(r_to_s)[0]==rk
is_=p.trans(p.trans(p.sym(l_to_i),step),r_to_s);assert p.eq(is_)==(p.I,p.S)
si=p.sym(is_)
a,b,c=p.L,p.Z,p.C(p.L,p.R)
base=equal_norm(p,p.C(a,p.B),p.C(b,p.B))
first=p.cart(p.C(a,p.T));assert p.eq(first)[1]==p.C(p.S,p.L)
first=p.trans(first,p.left(si,p.L));first=p.trans(first,p.cart(p.C(p.I,p.L)))
right=p.cart(p.C(c,p.D(a)));assert p.eq(first)[1]==p.eq(right)[1]
second=p.trans(first,p.sym(right))
third=equal_norm(p,p.C(c,p.D(b)),p.C(b,p.T))
lz=p.mp(p.mp(p.mp(p.ax(19,a,b,c),base),second),third);assert p.eq(lz)==(p.L,p.Z)
iz=p.left(lz,env);il,ir=p.eq(iz);iz=p.trans(p.trans(p.sym(p.cart(il)),iz),p.cart(ir));assert p.eq(iz)==(p.I,p.Z)
zs=p.trans(p.sym(iz),is_);assert p.eq(zs)==(p.Z,p.S)
# Reverse implication, with a separate local hypothesis.
q=P19();h2=q.hyp(q.E(q.Z,q.S));rev=q.left(h2,q.Z);rl,rr=q.eq(rev);rev=q.trans(q.sym(q.ax(2,q.Z)),rev);assert q.eq(rev)==(q.Z,q.C(q.S,q.Z))
# Independent schema-AST replay of both proof objects.
def tup(x):return tuple(tup(t)for t in x)if isinstance(x,list)else x
axes=[tup(x)for x in json.loads((L/'efa-machine/efa-sum-formulas.json').read_text())]
const=dict(zip('Z S L R ADD SUB EXP'.split(),['0','1','5','9','13','17','21']))
def check(proof):
 def ast(i):
  n=proof.a.nodes[i]
  if n[0]in const:return const[n[0]]
  if n[0]=='parameter':return 'v'+str(n[1])
  return({'SUM':'BR','Imp':'I'}.get(n[0],n[0]),ast(n[1]),ast(n[2]))
 def sub(f,env):return env.get(f,f)if isinstance(f,str)else(f[0],sub(f[1],env),sub(f[2],env))
 vals=[]
 for row,v in zip(proof.rows,proof.values):
  if row[0]=='AX':
   _,i,a,b,c=row;assert i!=5;f=sub(axes[i],{'a':ast(a),'b':ast(b),'c':ast(c)})
  elif row[0]=='HYP':f=ast(proof.hypotheses[row[1]])
  else:
   major,minor=vals[row[1]],vals[row[2]];assert major[0]=='I'and major[1]==minor;f=major[2]
  assert f==ast(v);vals.append(f)
 return {'rows':proof.rows,'values':proof.values,'nodes':proof.a.nodes,'hypotheses':proof.hypotheses,'checked_rows':len(vals)}
a=check(p);b=check(q)
result={'status':'TWO_WAY_GOAL_ADAPTER_PASS','old_to_new':a,'new_to_old':b,'old_to_new_endpoint':zs,'new_to_old_endpoint':rev,'schema5_used':False,'scope':'Local hypotheses are replaced by incoming proofs. Pure Horn AX/MP; no deduction theorem.'}
(H/'successor-goal-adapter.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
r={'status':result['status'],'old_to_new_rows':len(p.rows),'new_to_old_rows':len(q.rows),'artifact_sha256':hashlib.sha256((H/'successor-goal-adapter.json').read_bytes()).hexdigest(),'bytes':(H/'successor-goal-adapter.json').stat().st_size}
(H/'successor-goal-adapter-result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
