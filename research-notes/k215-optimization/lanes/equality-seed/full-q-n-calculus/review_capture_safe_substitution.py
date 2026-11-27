"""Independent bounded check of the exact fixed-shape S sweep.
Exercises arbitrary child-before-parent layouts; imports only source syntax helpers.
"""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
from collections import Counter
import ast,copy,hashlib,json,random
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2];THEORY=ROOT/'lanes/k-schema/viable-alternative'
NOTE='a3aea44a0acd294b5fbd90cdb626eeb6d453e66bfb5cb89d79ae2cec3ad2cad8'
assert hashlib.sha256((THEORY/'capture-safe-substitution-bounded-history.txt').read_bytes()).hexdigest()==NOTE
raw=(THEORY/'build_native_recursive_example.py').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='03b85864995b80f6248d2ae93c03b2bc5b3f4ea2aa587be18bf1f2ce9fddb5b3'
ns={'lru_cache':lru_cache}
parsed=ast.parse(raw)
exec(compile(ast.Module(body=[x for x in parsed.body if isinstance(x,ast.FunctionDef) and x.name in ('labs','fv','subst')],type_ignores=[]),'<pinned source syntax helpers>','exec'),ns)
reference=ns['subst'];fv=ns['fv'];labs=ns['labs']
# Own table constructor, also used in previously checked intake diagnostics.
p=ast.parse((HERE/'check_positive_parse_retained_ast.py').read_text(encoding='utf-8-sig'))
n2={'Counter':Counter}
exec(compile(ast.Module(body=[x for x in p.body if isinstance(x,ast.FunctionDef)],type_ignores=[]),'<own table builder>','exec'),n2)
records=n2['records']
rng=random.Random(219)

def shuffled(rows):
 remaining=set(range(len(rows)));order=[]
 while remaining:
  available=[]
  for j in remaining:
   r=rows[j];children=[r[4],r[5]]if r[0]==3 else[r[4]]if r[0]==4 else[]
   if all(k not in remaining for k in children):available.append(j)
  j=rng.choice(available);order.append(j);remaining.remove(j)
 mapping={j:i for i,j in enumerate(order)};out=[]
 for j in order:
  r=rows[j].copy();tag=r[0]
  if tag in(3,4):r[4]=mapping[r[4]]
  if tag==3:r[5]=mapping[r[5]]
  r[6]=len(rows)if r[6]==len(rows)else mapping[r[6]];out.append(r)
 return out

def sweep(a,x,y):
 rows=shuffled(records(a));s=len(rows);anc=[[False]*s for _ in rows]
 for j in reversed(range(s-1)):
  parent=rows[j][6]
  for k in range(s):anc[j][k]=(k==parent or anc[parent][k])
 desc=lambda i,j:i==j or anc[j][i]
 def free_at(labels,i,j,slot,v):
  return rows[j][0]==1 and desc(i,j)and labels[j][slot]==v and not any(anc[j][k]and desc(i,k)and rows[k][0]==4 and labels[k][0]==v for k in range(s))
 def free(labels,i,v):return any(free_at(labels,i,j,slot,v)for j in range(s)for slot in range(2))
 def maximum(labels,i):
  return max([0]+[labels[j][q]for j in range(s)if desc(i,j)for q in(range(2)if rows[j][0]==1 else[0]if rows[j][0]==4 else[])])
 active=[False]*s;active[-1]=True;labels=[[r[2],r[3]]for r in rows]
 initialmax=max({x,y}|set(labs(a)));captures=0;branches=Counter();history=[]
 for i in reversed(range(s)):
  # Exact corrected invariant, before processing i.
  assert all(not active[j]or j<=i for j in range(s))
  for j in range(i+1):
   if not active[j]:assert not any(active[k]and anc[k][j]for k in range(s))
  assert not any(active[j]and active[k]and anc[j][k]for j in range(s)for k in range(s))
  old=copy.deepcopy(labels);oldactive=active.copy();new=copy.deepcopy(old);active[i]=False
  r=rows[i];tag=r[0];mode='inactive';w=0
  if oldactive[i]:
   if x==y:mode='same'
   elif tag==0:mode='false'
   elif tag==1:mode='atom';new[i]=[y if z==x else z for z in old[i]]
   elif tag==3:mode='imp';active[r[4]]=active[r[5]]=True
   elif old[i][0]==x:mode='shadow'
   elif not free(old,r[4],x):mode='vacuous'
   elif old[i][0]!=y:mode='safe';active[r[4]]=True
   else:
    mode='capture';w=1+max(x,y,maximum(old,r[4]));new[i][0]=w;active[r[4]]=True;captures+=1
    for j in range(s):
     for q in range(2):
      if free_at(old,r[4],j,q,y):new[j][q]=w
  labels=new;branches[mode]+=1
  assert max([x,y]+[v for pair in labels for v in pair])<=initialmax+captures
  history.append((i,mode,w))
 assert not any(active)
 out=[]
 for j,r in enumerate(rows):
  tag=r[0]
  if tag==0:t=('F',)
  elif tag==1:t=('R',*labels[j])
  elif tag==3:t=('I',out[r[4]],out[r[5]])
  else:t=('Q',labels[j][0],out[r[4]])
  out.append(t)
 assert out[-1]==reference(a,x,y)
 assert fv(out[-1])==(fv(a)-{x})|({y}if x in fv(a)else set())
 assert len(records(out[-1]))==s
 return branches,len(history)

def random_tree(budget):
 if budget<2 or rng.randrange(4)==0:return ('F',)if rng.randrange(5)==0 else('R',rng.randrange(1,6),rng.randrange(1,6))
 if budget<3 or rng.randrange(2)==0:return ('Q',rng.randrange(1,6),random_tree(budget-1))
 split=rng.randrange(1,budget-1)
 return ('I',random_tree(split),random_tree(budget-1-split))
fixtures=[('Q',2,('Q',2,('R',1,2))),('Q',2,('I',('R',1,2),('Q',4,('R',1,2)))),('I',('Q',2,('R',1,2)),('Q',2,('R',1,2)))]
branches=Counter();states=0
for a in fixtures+[random_tree(9)for _ in range(120)]:
 for x,y in [(1,2),(2,1),(3,3),(4,5)]:
  b,n=sweep(a,x,y);branches+=b;states+=n
assert set(branches)=={'inactive','same','false','atom','imp','shadow','vacuous','safe','capture'}
result={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_CAPTURE_S_SWEEP_DIAGNOSTIC_PASS','note_sha256':NOTE,
 'cases':123*4,'processed_states':states,'branches':dict(branches),'arbitrary_postorder_layouts':True,
 'scope':'Bounded independent implementation and comparison to exact pinned subst; final conventional arithmetic review is separate.'}
(HERE/'capture-safe-substitution-independent-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result))
