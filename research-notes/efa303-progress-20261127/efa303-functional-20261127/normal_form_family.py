"""A recursor-free, explicitly typed normalization stress family.
Computes only n<=3 by direct higher-order evaluation; larger values symbolic.
No raw-C proof-size lower bound is asserted.
"""
import json,hashlib
from pathlib import Path
O=('o',)
def arrow(a,b):return ('arrow',a,b)
def tau(n):return O if n==0 else arrow(tau(n-1),tau(n-1))
def var(x):return ('var',x)
def app(f,x):return ('app',f,x)
def lam(x,t,b):return ('lam',x,t,b)
def dup(i):
 f='f'+str(i);x='x'+str(i)
 return lam(f,tau(i+1),lam(x,tau(i),app(var(f),app(var(f),var(x)))))
def term(n):
 t=dup(n)
 for i in reversed(range(n)):t=app(t,dup(i))
 return app(app(t,('succ',)),var('z'))
def typ(t,env):
 tag=t[0]
 if tag=='var':return env[t[1]]
 if tag=='succ':return arrow(O,O)
 if tag=='lam':
  _,v,a,b=t;return arrow(a,typ(b,dict(env,**{v:a})))
 if tag=='app':
  a=typ(t[1],env);b=typ(t[2],env)
  if a[0]!='arrow' or a[1]!=b:raise ValueError('ill-typed application')
  return a[2]
 raise ValueError('term')
def type_size(t):return 1 if t==O else 1+type_size(t[1])+type_size(t[2])
def size(t):
 if t[0] in ('var','succ'):return 1
 if t[0]=='app':return 1+size(t[1])+size(t[2])
 return 1+type_size(t[2])+size(t[3])
def evaluate(t,env,counts):
 counts['visits']+=1
 if t[0]=='var':return env[t[1]]
 if t[0]=='succ':
  def s(x):counts['S_calls']+=1;return x+1
  return s
 if t[0]=='lam':return lambda u:evaluate(t[3],dict(env,**{t[1]:u}),counts)
 if t[0]=='app':return evaluate(t[1],env,counts)(evaluate(t[2],env,counts))
 raise ValueError('term')
def tower(n):
 x=2
 for _ in range(n):x=1<<x
 return x
if __name__=='__main__':
 results=[]
 for n in range(4):
  t=term(n);assert typ(t,{'z':O})==O
  counts={'visits':0,'S_calls':0};m=evaluate(t,{'z':0},counts)
  assert m==tower(n)==counts['S_calls']
  results.append({'n':n,'fully_annotated_syntax_nodes':size(t),'normal_form_S_occurrences':m,'normal_form_nodes':2*m+1,'direct_evaluation':counts})
 # Large instances are typechecked but are NOT normalized or evaluated.
 sizes=[]
 for n in range(4,11):
  t=term(n);assert typ(t,{'z':O})==O
  sizes.append({'n':n,'fully_annotated_syntax_nodes':size(t),'normal_form_S_occurrences':'tower_'+str(n)+'(2); NOT evaluated'})
 # Mutation check: the low-order duplicator cannot consume a high-order one.
 try:typ(app(dup(0),dup(2)),{'z':O})
 except ValueError:negative=True
 else:raise AssertionError('bad type accepted')
 out={'status':'PASS','computed':results,'typechecked_only':sizes,'negative_wrong_type':negative,'scope':'non-elementary output of full typed normal-form printing only; not a lower bound on OC'}
 p=Path(__file__).with_name('normal-form-receipt.json');p.write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8',newline='\n')
 print(json.dumps(out,indent=2))
