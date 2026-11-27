"""Bind the PRA iteration AX body and unchanged target-5 driver to source."""
from pathlib import Path
import sys,json,time
import pra_iter12_emitter as p
import pra_iter_horn13 as h
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'q-machine'))
import c0_driver as d
s=p.s;start=time.monotonic()
inc=('CI',1)
mac={k:d.mac[k] for k in ('a','b','c','readA','readB')}
for n in (0,1,5,9):mac[str(n)]=d.mac['Z'] if n==0 else p.sp.serial([d.mac['Z']]+[inc]*n)
mac['I']=d.mac['I'];mac['E']=(d.mac['I'],inc);mac['C']=p.e.mac['I']
mac['R']=p.sp.serial([mac['C'],inc,inc]);mac['P']=p.sp.serial([mac['C'],inc,inc,inc])
words=['readB','readA']+[t for _,f in p.axioms13 for t in p.tokens(f)]
oldrows=s.sites(d.base)
newrows=json.loads(Path(__file__).with_name('pra-iter12-c0-driver.sites.json').read_text())
new=s.tree(newrows);word=d.flat(new);oldword=d.flat(d.base)
expanded=sum((d.flat(mac[k]) for k in words),())
end=41+len(expanded);shift=len(expanded)-(3037-41)
assert word[:41]==oldword[:41]
assert word[41:end]==expanded
assert word[end:]==oldword[3037:]
canonical=p.sp.apply_closed_splices(d.base,{(41,3037):p.sp.serial([mac[k] for k in words])})
assert s.graph_intervals(s.sites(canonical))==s.graph_intervals(newrows)==s.graph_arithmetic(newrows)[0]

u=('u',);v=('v',);delta=('delta',);y=('y',);c=('c',)
regs={'a':u,'b':v,'c':c};stack=[('tail',)];top=('oldtop',)
for k in words:
    if k=='readA':regs['a']=('plus',u,delta)
    elif k=='readB':regs['b']=('plus',v,y)
    elif k in regs:stack.append(top);top=regs[k]
    elif k.isdigit():stack.append(top);top=int(k)
    else:
        mult,offset={'C':(4,0),'R':(4,2),'P':(4,3),'I':(2,0),'E':(2,1)}[k]
        top=(mult,offset,stack.pop(),top)
def symbolic(t):
    if isinstance(t,str):return int(t) if t.isdigit() else regs[t]
    k,a,b=t;mult,offset={'C':(4,0),'R':(4,2),'P':(4,3),'I':(2,0),'E':(2,1)}[k]
    return (mult,offset,symbolic(a),symbolic(b))
expected=[symbolic(t) for _,t in p.axioms13]
assert stack==[('tail',),('oldtop',)]+expected[:-1] and top==expected[-1]
assert h.axiom(12,0,0,1)>0 and h.axiom(12,0,0,1)%2==0


def run(tokens,params):
    tree=(p.balance([mac[k] for k in tokens]),('CH',None))
    rows=s.sites(tree);cfg=s.graph_intervals(rows)
    assert cfg==s.graph_arithmetic(rows)[0]
    rs=[0]*9
    for k,v in params.items():rs[{'a':4,'b':5,'c':3}[k]]=v
    before=rs[:];at=0
    for step in range(100000):
        (op,*arg),targets=cfg[at]
        if op=='halt':
            assert all(rs[k]==before[k] for k in (0,3,4,5,8))
            assert rs[2]==rs[6]==rs[7]==0
            return rs[1],step
        if op=='increment':rs[arg[0]]+=1;at=targets[0]
        elif op=='decrement':
            r=arg[0]
            if rs[r]:rs[r]-=1;at=targets[1]
            else:at=targets[0]
        else:at=targets[0]
    raise AssertionError('macro bound')
cases=0;maximum=0
for a in range(6):
 for b in range(6):
  for tag,mult,off in [('C',4,0),('P',4,3),('R',4,2),('I',2,0),('E',2,1)]:
   value,n=run(['a','b',tag],dict(a=a,b=b,c=3));assert value==mult*h.pair(a,b)+off
   cases+=1;maximum=max(maximum,n)
for k in ('0','1','5','9'):
 value,n=run([k],{});assert value==int(k);cases+=1
cfg=s.graph_intervals(newrows);goal=3044+shift
assert [r[1:] for r in newrows[goal:goal+5]]==[['CI',6]]*5
for candidate in range(14):
 rs=[0]*9;rs[1]=2;rs[2]=h.pair(3,4);rs[5]=candidate;at=goal;halted=False
 for step in range(10000):
  if at==3075+shift:break
  (op,*arg),targets=cfg[at]
  if op=='halt':halted=True;break
  if op=='increment':rs[arg[0]]+=1;at=targets[0]
  elif op=='decrement':
   r=arg[0]
   if rs[r]:rs[r]-=1;at=targets[1]
   else:at=targets[0]
  else:at=targets[0]
 else:raise AssertionError('goal bound')
 assert halted==(candidate==5),(candidate,at,rs)
 if not halted:assert rs[1]==2 and rs[5]==3 and rs[2]==4 and rs[6]==rs[7]==0
result={'status':'PASS','source_body_identity':True,'full_cfg_agreement':True,
        'symbolic_AX_rows':12,'primitive_macro_cases':cases,'maximum_macro_steps':maximum,
        'goal_test_cases':14,'last_discard_axiom_positive_implication':True,
        'seconds':time.monotonic()-start,
        'scope':'source-level composition, bounded macro/goal tests; no literal binary simulation proof'}
Path(__file__).with_name('pra-iter12-driver-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result,indent=2))
