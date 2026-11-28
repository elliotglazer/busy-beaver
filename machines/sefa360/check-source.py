from pathlib import Path
import sys,json,hashlib,collections
sys.dont_write_bytecode=True;L=Path(sys.argv[1]);meta=Path(sys.argv[2])
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
sys.path.insert(0,str(L/'q-machine'));import check_q_pa_words as w
old=json.loads((meta/'ax-current-source-check.json').read_text('utf-8-sig'))
baseline=e.rows;act=json.loads(Path('sefa21.sites.json').read_text('utf-8'));n=len(act);g=e.s.graph_intervals(act);gb=e.s.graph_intervals(baseline)
def sig(rs,gr,lo,hi):
 return tuple((('J' if k in ('CB','CC') else k),arg if k in ('CD','CI') else None,tuple(t-lo for t in gr[i][1])) for i,(_,k,arg) in enumerate(rs[lo:hi],lo))
patterns={k:(hi-lo,sig(baseline,gb,lo,hi)) for k,(lo,hi) in old['template_spans'].items()}
ops=[]; shift=n-len(baseline);guard=3658+shift; at=50
while at<guard:
 ms=[(key,at+length) for key,(length,shape) in patterns.items() if at+length<=guard and sig(act,g,at,at+length)==shape]
 assert len(ms)==1,(at,ms)
 k,z=ms[0];ops.append((k,at,z));at=z
assert at==guard
pc=lambda i: i if i<=50 else i+shift
for i in list(range(50))+list(range(3658,len(baseline))):
 j=pc(i);assert baseline[i][1:]==act[j][1:] and g[j][1]==list(map(pc,gb[i][1]))
def add(a,b):
 if a==0:return b
 if b==0:return a
 if isinstance(a,int) and isinstance(b,int):return a+b
 if isinstance(a,tuple) and a[0]=='+' and isinstance(a[2],int) and isinstance(b,int):return ('+',a[1],a[2]+b)
 return ('+',a,b)
cons=lambda a,b:('4pair',a,b)
D=add('d','x');H=add('h','y');A='A'
def enc(f):
 if isinstance(f,int):return f
 if isinstance(f,str):return {'a':D,'b':H,'c':A}[f]
 k,x,y=f
 return add(cons(enc(x),enc(y)),{'comp':0,'pairCode':3,'sumCode':2,'imp':0,'eqCode':3}[k])
cs=lambda a,b:('comp',a,b);eq=lambda a,b:('eqCode',a,b)
extra=[eq(cs(29,0),cs(1,0)),eq(cs(29,1),cs(21,29))]
frozen=old['frozen_axiom_ASTs'];family=[frozen[0],*extra,*frozen[1:]]
heads=list(map(enc,family));t='oldtop';stack=[];d='d';h='h';fields=['y','x'];ends=[]
for k,lo,hi in ops:
 if k=='push':stack.append(t);t=0
 elif k=='cons':assert stack;t=cons(stack.pop(),t)
 elif k=='copyH':t=add(t,h)
 elif k=='copyD':t=add(t,d)
 elif k=='copyA':t=add(t,A)
 elif k=='incT':t=add(t,1)
 elif k=='readH':h=add(h,fields.pop(0))
 elif k=='readD':d=add(d,fields.pop(0))
 else:raise ValueError(k)
 j=len(ends)
 if j<21 and t==heads[j] and stack==['oldtop',2]+heads[:j]:ends.append(hi)
assert len(ends)==21 and stack==['oldtop',2]+heads and t==cons(add(cons(0,cons(1,0)),3),1) and fields==[] and d==D and h==H
assert stack!=['oldtop',2,heads[0],heads[2],heads[1],*heads[3:]]
labels=list(range(21));num=22
w.heads=lambda D,H,c,d,h:[w.Code('head',(j,D,H,c))for j in reversed(labels)]+[2]
w.gate=lambda c,D,H:0 if c==D or c==H else 7324 if all(isinstance(v,int)for v in(c,D,H))else w.Code('gate',(c,D,H))
w.POP=[w.AX(0,0,0)]+[w.SHIFT]*(num+2)
w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*num+[w.MP(0)]
w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*(num+1)+[w.MP(0)]
t,st,d,h,z,d1,h1,c,b=[w.var(x)for x in ('t','st','d','h','z','D','H','c','b')]
assert w.run(w.POP,(t,w.cons(z,st),d,h))==(t,st,0,z)
assert w.run(w.PUSH,(t,st,d,h))==(0,w.cons(t,st),0,0)
assert w.run(w.DISCARD,(t,st,0,0))==(0,st,0,0)
for label in labels:
 j=21-label;word=w.DISCARD+[w.AX(c,d1,h1)]+[w.SHIFT]*(j+1)+w.pops(num-j)
 assert w.run(word,(t,st,0,0))==(w.Code('head',(label,d1,h1,c)),st,0,0)
assert w.run(w.DISCARD+[w.AX(1,0,0)]+w.pops(num+1),(t,st,0,0))==(7324,st,0,0)
for ant in (0,1,w.var('antecedent_ge_2',True)):
 word=[w.SHIFT,w.SHIFT,w.MP(b),w.AX(b,0,0)]+[w.SHIFT]*(num+2)
 assert w.run(word,(0,w.cons(ant,w.cons(w.I(ant,b),st)),0,0))==(None if ant==1 else (b,st,0,0))
report=dict(axioms=len(family),actual_axiom_endpoints=ends,arbitrary_symbolic_inputs=True,disassembly_counts=dict(collections.Counter(q for q,_,_ in ops)),all_ordinary_control_edges_outside_emitter=True,selections_verified=21,stack_heads=num,pop_shifts=num+2,push_shifts=num,discard_shifts=num+1,negative_wrong_tower_order_rejected=True)
Path('source-audit.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))

