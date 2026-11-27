"""Bounded execution of emitted register macros plus Q's arithmetic model."""
import json,time
from pathlib import Path
import q_emitter as q

def pair(a,b):return (a+b)*(a+b+1)//2+b

def run(tokens,params):
    tree=(q.balance([q.mac[t] for t in tokens]),('CH',None))
    rows=q.s.sites(tree); graph,_=q.s.graph_arithmetic(rows)
    assert graph==q.s.graph_intervals(rows)
    regs=[0]*9
    for k,v in params.items():regs[{'a':4,'b':5,'c':3,'u':8}[k]]=v
    original=list(regs);at=0
    for steps in range(1_000_000):
        op,targets=graph[at]
        if op[0]=='halt':
            assert all(regs[i]==original[i] for i in (0,3,4,5,8))
            assert regs[2]==regs[6]==regs[7]==0
            return regs[1],steps
        if op[0]=='increment':regs[op[1]]+=1;at=targets[0]
        elif op[0]=='decrement':
            r=op[1]
            if regs[r]:regs[r]-=1;at=targets[1]
            else:at=targets[0]
        else:at=targets[0]
    raise AssertionError('Bounded macro run exceeded its limit')

# Explicit total application model on standard naturals.
def app(h,x):
    if h==1:return x+1
    if h==3:return max(x-1,0)
    if h==5:return 8*x+2
    if h==7:return 8*x+4
    if h%8==2:return (h-2)//8+x
    if h%8==4:return (h-4)//8*x
    return 0

def val(t,env):
    if isinstance(t,str):return int(t) if t.isdigit() else env[t]
    op,a,b=t
    if op=='A':return app(val(a,env),val(b,env))
    if op=='E':return val(a,env)==val(b,env)
    if op=='I':return not val(a,env) or val(b,env)
    raise AssertionError(op)

start=time.monotonic();cases=0;maximum=0
for x in range(8):
 for y in range(8):
  for left,right in [('a','b'),('u','c')]:
   for tag,extra in [('I',0),('A',0),('E',1)]:
    got,steps=run([left,right,tag],{left:x,right:y})
    assert got==2*pair(x,y)+extra
    cases+=1;maximum=max(maximum,steps)
for constant in ('0','1','3','5','7'):
 got,steps=run([constant],{});assert got==int(constant);cases+=1
arithmetic_cases=0
for x in range(24):
 for y in range(24):
  for name,t in q.axioms[:7]:
   assert val(t,{'a':x,'b':y}) is True,(name,x,y)
   arithmetic_cases+=1
assert app(0,0)==0 and val(q.F,{}) is False
result={'status':'PASS_BOUNDED_REGISTER_AND_ARITHMETIC_CHECKS','register_macro_cases':cases,
 'max_macro_steps':maximum,'arithmetic_axiom_cases':arithmetic_cases,'false_target_in_explicit_model':True,
 'seconds':time.monotonic()-start,
 'scope':'Bounded source macro execution and standard-model instances; not full TM correctness or Q proof translation.'}
Path(__file__).with_name('q-macro-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result))
