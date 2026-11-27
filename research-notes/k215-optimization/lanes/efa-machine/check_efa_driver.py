"""Exact symbolic AX composition and bounded target29 NIP tests."""
from pathlib import Path
import json,sys
import efa_machine as m
import efa_horn as h
q,s,d=m.q,m.s,m.d
here=Path(__file__).parent
is_sum='--sum' in sys.argv
if is_sum:
    import price_efa_sum as sum_price
    import efa_sum as h
axes=sum_price.axes if is_sum else q.axes
rows=json.loads((here/('efa-sum.sites.json' if is_sum else 'efa-machine.sites.json')).read_text())
report=json.loads((here/('efa-sum-build.json' if is_sum else 'efa-machine-build.json')).read_text())

u=('var','u');oldh=('var','oldh');delta=('var','delta');y=('var','y');c=('var','c')
regs={'a':u,'b':oldh,'c':c};stack=[('tail',)];top=('oldT',)

def execute(k):
    global top
    if k=='readB':regs['b']=('sum',oldh,y)
    elif k=='readA':regs['a']=('sum',u,delta)
    elif k in regs:stack.append(top);top=regs[k]
    elif k.isdigit():stack.append(top);top=int(k)
    else:
        left=stack.pop();factor,offset={'C':(4,0),'BR':(4,2),'P':(4,3),'I':(2,0),'E':(2,1)}[k]
        top=('pair',factor,offset,left,top)

def symbolic(t):
    if isinstance(t,str):return int(t) if t.isdigit() else regs[t]
    factor,offset={'C':(4,0),'BR':(4,2),'P':(4,3),'I':(2,0),'E':(2,1)}[t[0]]
    return ('pair',factor,offset,symbolic(t[1]),symbolic(t[2]))

execute('readB');execute('readA')
for formula in axes:
    for token in q.tokens(formula):execute(token)
expected=list(map(symbolic,axes))
assert stack==[('tail',),('oldT',)]+expected[:-1] and top==expected[-1]
last=h.axiom(19 if is_sum else 21,0,0,1);assert last>0 and last%2==0

cfg=s.graph_intervals(rows)
# The generated source records the unchanged tail. Reconstruct shift directly.
oldlen=len(s.sites(d.base));extra_goal=24
shift=len(rows)-oldlen-extra_goal
goal_at=3044+shift
assert [r[1:] for r in rows[goal_at:goal_at+29]]==[['CI',6]]*29
stop=3075+shift+extra_goal
cases=0
for candidate in range(36):
    rs=[0]*9;rs[1]=2;rs[2]=h.pair(3,4);rs[5]=candidate
    at=goal_at;halted=False
    for steps in range(10000):
        if at==stop:break
        (op,*args),nexts=cfg[at]
        if op=='halt':halted=True;break
        if op=='increment':rs[args[0]]+=1;at=nexts[0]
        elif op=='decrement':
            r=args[0]
            if rs[r]:rs[r]-=1;at=nexts[1]
            else:at=nexts[0]
        else:at=nexts[0]
    else:raise AssertionError('bounded NIP test limit')
    assert halted==(candidate==29),(candidate,rs,at)
    if not halted:assert rs[1]==2 and rs[5]==3 and rs[2]==4 and rs[6]==rs[7]==0
    cases+=1
out={'status':'PASS_SOURCE_BINDING_CHECKS','symbolic_AXIOM_rows':len(expected),
     'parameter_reads_preserved':True,'last_discard_row_positive':True,
     'literal_goal_increments':29,'NIP_goal_cases':cases,
     'source_sha256':report['source_sha256'],
     'scope':'Exact source composition plus bounded target test; not full TM verification'}
(here/('efa-sum-driver-check.json' if is_sum else 'efa-driver-check.json')).write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))

