"""Bounded register-macro and emitter/checker agreement tests for PRA."""
import json,time
from pathlib import Path
import pra_emitter as p
import pra_horn13 as h

def run(tokens,params):
    tree=(p.balance([p.mac[t] for t in tokens]),('CH',None))
    rows=p.s.sites(tree);graph,_=p.s.graph_arithmetic(rows)
    assert graph==p.s.graph_intervals(rows)
    regs=[0]*9
    for key,val in params.items():regs[{'a':4,'b':5,'c':3}[key]]=val
    original=list(regs);at=0
    for step in range(1_000_000):
        op,targets=graph[at]
        if op[0]=='halt':
            assert all(regs[i]==original[i] for i in (0,3,4,5,8))
            assert regs[2]==regs[6]==regs[7]==0
            return regs[1],step
        if op[0]=='increment':regs[op[1]]+=1;at=targets[0]
        elif op[0]=='decrement':
            r=op[1]
            if regs[r]:regs[r]-=1;at=targets[1]
            else:at=targets[0]
        else:at=targets[0]
    raise AssertionError('bounded macro step limit')

def numeric(t,env):
    if isinstance(t,str):return int(t) if t.isdigit() else env[t]
    op,a,b=t;a=numeric(a,env);b=numeric(b,env)
    return {'C':h.C,'P':h.P,'R':h.Rec,'E':h.E,'I':h.Imp}[op](a,b)

start=time.monotonic();cases=0;maximum=0
for a in range(6):
 for b in range(6):
  for tag,mult,offset in [('C',4,0),('P',4,3),('R',4,2),('I',2,0),('E',2,1)]:
   got,steps=run(['a','b',tag],dict(a=a,b=b))
   assert got==mult*h.pair(a,b)+offset
   cases+=1;maximum=max(maximum,steps)
for const in ('0','1','5','9'):
 got,steps=run([const],{});assert got==int(const);cases+=1
agreement=0
for a in range(4):
 for b in range(4):
  for c in range(4):
   for i,(_,t) in enumerate(p.axioms13):
    assert numeric(t,dict(a=a,b=b,c=c))==h.axiom(i,a,b,c)
    agreement+=1
result={'status':'PASS','register_macro_cases':cases,'maximum_macro_steps':maximum,
        'emitter_checker_agreement_cases':agreement,'seconds':time.monotonic()-start,
        'scope':'bounded source macros and exact numeric formula agreement; not full TM correctness'}
Path(__file__).with_name('pra-macro-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result,indent=2))
