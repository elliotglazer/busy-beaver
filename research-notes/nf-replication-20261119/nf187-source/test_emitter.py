"""Run decoded source basic blocks with proved stack macros, executing guard instructions directly."""
import fused_source as f
import json
from pathlib import Path
out=f.out
program=f.commands(json.loads((out/"nf-fused.sites.json").read_bytes()))
def pair(x,y): return (x+y)*(x+y+1)//2+y
def imp(x,y):return 2*pair(x,y)
def ap(x,y):return imp(x,y)+1
def wit(x,y):return imp(x,y)+2
def expected(a,b,c,u):
    e=ap(ap(a,b),b); rhs=ap(ap(0,a),b);w=wit(a,b)
    return [
        imp(imp(imp(c,u),a),imp(imp(a,c),imp(b,c))),
        imp(e,ap(1,rhs)) if c==0 else imp(imp(e,3),ap(3,rhs)),
        imp(ap(c,b),ap(ap(a,c),ap(a,b))),
        imp(ap(a,c),ap(ap(c,b),ap(a,b))),
        ap(ap(ap(ap(3,c),a),b),ap(ap(c,wit(b,b)),ap(a,b))),
        imp(ap(a,b),imp(ap(a,c),ap(c,b))),
        imp(ap(ap(b,w),ap(a,w)),ap(a,b)),
        ap(ap(wit(b,b),a),b)]
# Compile each independently delimited structured macro to absolute CFG.
def compile_code(node,pc,last,breaks,continues):
    if isinstance(node,list):
        k,x=node
        if k=="CI":return [(k,x,last)]
        if k=="CD":return [(k,x,breaks[0],last,False)]
        return [("J",(breaks if k=="CB" else continues)[x-1])]
    n=len(f.flatten(node[0],""));mid=pc+n
    return compile_code(node[0],pc,mid,[last]+breaks,continues)+compile_code(node[1],mid,last,breaks,[pc]+continues)
macro_name={repr(v):k for k,v in f.macro.items()}
starts={};pc=40
for unit in f.units:
    n=len(f.flatten(unit,""));end=pc+n
    compiled=compile_code(unit,pc,end,[],[])
    assert program[pc:end]==compiled,(pc,n)
    if unit==f.conditional:
        starts[pc]=("guard",pc+1); starts[pc+1]=("restore",pc+2)
        subpc=pc+2
        for m in f.row[7][7:-7]:
            w=len(f.flatten(m,""));starts[subpc]=(macro_name[repr(m)],subpc+w);subpc+=w
        assert subpc==end
    else: starts[pc]=(macro_name[repr(unit)],end)
    pc=end
def run(u,d,b,c,old):
    regs=[11,old[0],None,c,u,b,0,0,None];stack=old[1:].copy()
    inp=[0,d,123];pc=40
    while pc in starts:
        op,nxt=starts[pc];t=regs[1]
        if op=="guard":
            _,r,z,p,_=program[pc]
            if regs[r]==0:pc=z;continue
            regs[r]-=1;pc=p;continue
        if op=="restore":regs[3]+=1
        elif op.startswith("push"):
            stack.insert(0,t);r=int(op[4:]);regs[1]=regs[r] if r else 0
        elif op=="incTop":regs[1]+=1
        elif op in ("eqn","ap","imp","witness"):
            left=stack.pop(0);regs[1]={"ap":ap,"eqn":ap,"imp":imp,"witness":wit}[op](left,t)
        elif op.startswith("read"):regs[int(op[4:])]+=inp.pop(0)
        elif op.startswith("clear"):regs[int(op[5:])]=0
        else:raise ValueError(op)
        pc=nxt
    assert pc==2646
    assert [regs[1]]+stack==expected(u+d,b,c,u)[::-1]+old
    assert regs[0]==11 and regs[3:8]==[c,0,0,0,0] and inp==[123]
cases=0
for u in range(4):
 for d in range(4):
  for b in range(4):
   for c in range(4):
    for old in ([13,5,7],[0,81,0,2]):
     run(u,d,b,c,old);cases+=1
print("eight-row macro-accelerated source runs",cases)
