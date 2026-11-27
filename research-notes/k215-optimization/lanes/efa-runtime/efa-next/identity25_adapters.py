from pathlib import Path
import sys,json,hashlib
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parents[1];sys.path.insert(0,str(L/'efa-machine'))
from sum_symbolic import Proof,System
class NewProof(Proof):
 def __init__(self):
  super().__init__();self.oldI=self.I;self.J=self.a.put('J');self.I=self.J;self.B=self.P(self.Z,self.J);self.hypotheses=[]
 def ax(self,i,a=None,b=None,c=None):
  assert i!=5
  return super().ax(i,a,b,c)
 def hyp(self,value):
  i=len(self.hypotheses);self.hypotheses.append(value);return self.emit(['HYP',i],value)
p=NewProof();a,b,c=[p.V(i)for i in range(3)]
l=p.trans(p.ax(1,p.L),p.sym(p.ax(3,p.L,p.R)))
r=p.trans(p.ax(1,p.R),p.sym(p.ax(4,p.L,p.R)))
ji=p.mp(p.mp(p.ax(18,p.J,p.oldI),l),r);assert p.eq(ji)==(p.J,p.oldI)
bjbi=p.pair_cong(p.refl(p.Z),ji);oldB=p.P(p.Z,p.oldI)
endpoints={'J_equals_oldI':ji}
endpoints['row1']=p.trans(p.sym(p.right(a,ji)),p.ax(1,a))
endpoints['row6']=p.trans(p.sym(p.right(p.SUM(a,b),bjbi)),p.ax(6,a,b))
arg=p.pair_cong(ji,p.refl(p.Z))
for row,fun in [(8,p.ADD),(10,p.SUB)]:
 endpoints['row'+str(row)]=p.trans(p.trans(p.sym(p.right(fun,arg)),p.ax(row)),ji)
endpoints['row11']=p.trans(p.sym(p.right(p.SUB,bjbi)),p.ax(11))
h1=p.hyp(p.E(p.C(a,oldB),p.C(b,oldB)))
h2=p.hyp(p.E(p.C(a,p.T),p.C(c,p.D(a))))
h3=p.hyp(p.E(p.C(c,p.D(b)),p.C(b,p.T)))
newh1=p.trans(p.trans(p.right(a,bjbi),h1),p.sym(p.right(b,bjbi)))
endpoints['row19_under_old_premises']=p.mp(p.mp(p.mp(p.ax(19,a,b,c),newh1),h2),h3)
# Replay AX against separately rewritten frozen AST, not NewProof.axiom.
def tup(x):return tuple(tup(y)for y in x)if isinstance(x,list)else x
oldaxes=[tup(x)for x in json.loads((L/'efa-machine/efa-sum-formulas.json').read_text())]
oldI=('P','5','9')
def replaceI(t):
 if t==oldI:return '25'
 if isinstance(t,str):return t
 return(t[0],replaceI(t[1]),replaceI(t[2]))
newaxes=list(map(replaceI,oldaxes))
constants={'Z':'0','S':'1','L':'5','R':'9','ADD':'13','SUB':'17','EXP':'21','J':'25'}
def ast(i):
 node=p.a.nodes[i];op=node[0]
 if op in constants:return constants[op]
 if op=='parameter':return 'v'+str(node[1])
 return({'SUM':'BR','Imp':'I'}.get(op,op),ast(node[1]),ast(node[2]))
def sub(f,env):return env.get(f,f)if isinstance(f,str)else(f[0],sub(f[1],env),sub(f[2],env))
checked=[]
for row,value in zip(p.rows,p.values):
 if row[0]=='AX':
  _,i,x,y,z=row;assert i!=5;f=sub(newaxes[i],{'a':ast(x),'b':ast(y),'c':ast(z)})
 elif row[0]=='MP':
  major,minor=checked[row[1]],checked[row[2]];assert major[0]=='I'and major[1]==minor;f=major[2]
 elif row[0]=='HYP':f=ast(p.hypotheses[row[1]])
 else:raise AssertionError(row)
 assert f==ast(value);checked.append(f)
for row in(1,6,8,10,11):
 assert checked[endpoints['row'+str(row)]]==sub(oldaxes[row],{'a':ast(a),'b':ast(b),'c':ast(c)})
assert checked[endpoints['row19_under_old_premises']]==('E',ast(a),ast(b))
assert checked[ji]==('E','25',oldI)
artifact={'status':'SYMBOLIC_OLD_ROW_ADAPTERS_CHECKED','new_atomic_identity_code':25,'old_composite_identity_code':459,'nodes':p.a.nodes,'rows':p.rows,'values':p.values,'hypotheses':p.hypotheses,'endpoints':endpoints,'endpoint_AST':{k:checked[v]for k,v in endpoints.items()},'axiom_schema_source_sha256':hashlib.sha256((L/'efa-machine/efa-sum-formulas.json').read_bytes()).hexdigest(),'new_schemas':newaxes,'forbidden_schema':5}
(H/'identity25-adapters.json').write_text(json.dumps(artifact,separators=(',',':'))+'\n')
r={'status':artifact['status'],'proof_rows':len(p.rows),'term_formula_nodes':len(p.a.nodes),'J_equals_oldI_row':ji,'endpoints':endpoints,'artifact_sha256':hashlib.sha256((H/'identity25-adapters.json').read_bytes()).hexdigest(),'artifact_bytes':(H/'identity25-adapters.json').stat().st_size}
(H/'identity25-adapter-result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
