"""Source/command calibration of the native-driver PRA12 candidate."""
from pathlib import Path
import sys,json,hashlib,itertools
sys.dont_write_bytecode=True
import pra_pa_driver as a
H=Path(__file__).resolve().parent;L=H.parent
sys.path.insert(0,str(L/'q-machine'))
import check_q_pa_words as w
import check_q_pa_source as p
q=a.e;s=a.s
source=H/'pra-native-pa.sites.json';raw=source.read_bytes();assert hashlib.sha256(raw).hexdigest()=='58573c8f074c845c369c81b4ea826aca7277911c08fcdd8d385cc6c649a7448e'
# Independently written exact12 shapes from the calibration owner.
C=lambda x,y:('C',x,y);P=lambda x,y:('P',x,y);It=lambda x,y:('R',x,y);E=lambda x,y:('E',x,y);I=lambda x,y:('I',x,y)
x,y,z='a','b','c';ID=P('5','9');B=P('0',ID);T=P(C('1','5'),'9')
expected=[E(C(C(x,y),z),C(x,C(y,z))),E(C(x,ID),x),E(C('0',x),'0'),E(C('5',P(x,y)),x),E(C('9',P(x,y)),y),E(C(It(x,y),B),x),E(C(It(x,y),T),C(y,It(x,y))),I(E(z,x),I(E(z,y),E(x,y))),I(E(x,y),E(C(x,z),C(y,z))),I(E(x,y),E(C(z,x),C(z,y))),I(E(C('5',x),C('5',y)),I(E(C('9',x),C('9',y)),E(x,y))),I(E(C(x,B),y),I(E(C(x,T),C(z,x)),E(x,It(y,z))))]
assert json.loads(json.dumps(expected))==[f for _,f in a.axes]
ts=[t for _,f in a.axioms for t in a.tokens(f)];emitter=a.balance([a.mac[t]for t in ts]);unoptimized=a.sp.apply_closed_splices(q.tree,{(503,3658):emitter});unoptimized=a.sp.apply_closed_splices(unoptimized,{(50,131):a.mac['2']})
rows=json.loads(raw);assert [r[1:]for r in rows]==[r[1:]for r in s.sites(unoptimized)];assert s.graph_intervals(rows)==s.graph_intervals(s.sites(unoptimized))==s.graph_arithmetic(rows)[0]
# Exact unchanged22-op PA prefix following replacement of U by dummy2.
ops=['readH','push','copyH','push','copyD','cons','readD','push','copyD','cons','push','copyD','push','copyH','cons','push','copyA','push','copyH','cons','cons','cons']
top,stack=2,['old_top'];regs={'a':'selector','d':'old_d','h':'old_h'}
def push(v):
 global top
 stack.append(top);top=v
for op in ops:
 if op=='push':push(0)
 elif op.startswith('copy'):top=p.add(top,regs[{'copyA':'a','copyD':'d','copyH':'h'}[op]])
 elif op=='cons':top=p.C(4,0,stack.pop(),top)
 elif op=='readH':regs['h']=p.add(regs['h'],'y')
 elif op=='readD':regs['d']=p.add(regs['d'],'x')
 else:raise AssertionError(op)
D,Hh,c,u=regs['d'],regs['h'],regs['a'],'old_d';rho=p.C(4,0,p.C(4,0,p.C(4,0,Hh,u),D),p.C(4,0,p.C(4,0,D,Hh),p.C(4,0,c,Hh)))
assert top==rho and stack==['old_top',2]
env={'a':D,'b':Hh,'c':c};off={'C':0,'I':0,'P':3,'E':3,'R':2}
def symbolic(f):
 if isinstance(f,str):return int(f)if f.isdigit()else env[f]
 op,x,y=f;return p.C(4,off[op],symbolic(x),symbolic(y))
for token in ts:
 if token in env:push(env[token])
 elif token.isdigit():push(int(token))
 else:top=p.C(4,off[token],stack.pop(),top)
assert top==316 and stack==['old_top',2,rho]+[symbolic(f)for _,f in a.axioms[:-1]]
# Full numerical match to the old reference12 schemas; terms not translated.
sys.path.insert(0,str(L/'pra-machine'));import pra_iter_horn12 as old
numeric=0
for vals in itertools.product(range(3),repeat=3):
 envn=dict(zip(('a','b','c'),vals))
 for j,(_,f)in enumerate(a.axes):assert a.enc(f,envn,False)==old.axiom(j,*vals);numeric+=1
# Native-source command algebra generalized to m14, bridge316, dummy2.
w.M=14;w.heads=lambda D,H,c,d,h:[w.Code('head',(j,D,H,c))for j in range(12,0,-1)]+[w.Code('rho',(D,c,H,d)),2]
def gate(c,D,H):
 if c==D or c==H:return 0
 if all(isinstance(v,int)for v in(c,D,H)):return 316
 return w.Code('gate',(c,D,H))
w.gate=gate;w.POP=[w.AX(0,0,0)]+[w.SHIFT]*(w.M+2);w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*w.M+[w.MP(0)];w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*(w.M+1)+[w.MP(0)]
t,st,d,h,ant,D,Hh,c,b=[w.var(n)for n in('t','st','d','h','ant','D','H','c','b')]
assert w.run(w.POP,(t,w.cons(ant,st),d,h))==(t,st,0,ant)
assert w.run(w.PUSH,(t,st,d,h))==(0,w.cons(t,st),0,0)
assert w.run(w.DISCARD,(t,st,0,0))==(0,st,0,0)
checks=3
for j in range(1,13):
 word=w.DISCARD+[w.AX(c,D,Hh)]+[w.SHIFT]*(j+1)+w.pops(w.M-j)
 assert w.run(word,(t,st,0,0))==(w.heads(D,Hh,c,0,0)[j-1],st,0,0);checks+=1
assert w.run(w.DISCARD+[w.AX(1,0,0)]+w.pops(w.M+1),(t,st,0,0))==(316,st,0,0);checks+=1
for u in(0,w.var('u',positive=True)):
 x=w.var('x');word=w.DISCARD+([]if u==0 else[w.MP(u)])+[w.AX(b,x,c)]+[w.SHIFT]*w.M+w.POP
 assert w.run(word,(t,st,0,0))==(w.Code('rho',(w.add(u,x),b,c,u)),st,0,0);checks+=1
for ant in(0,1,w.var('a>=2',positive=True)):
 word=[w.SHIFT,w.SHIFT,w.MP(b),w.AX(b,0,0)]+[w.SHIFT]*(w.M+2)
 assert w.run(word,(0,w.cons(ant,w.cons(w.I(ant,b),st)),0,0))==(None if ant==1 else(b,st,0,0));checks+=1
out={'status':'PASS_SOURCE_AND_COMMAND_CONTRACTS','source_sha256':hashlib.sha256(raw).hexdigest(),'exact_old_schemas':12,'numeric_reference_cases':numeric,'symbolic_prefix_operations':len(ops),'symbolic_emitted_formulas':13,'instruction_word_and_CFG_checked':True,'stack':'[A12,...,A1,rho8,2,old_top] ++ old_stack','before_guard_top':316,'after_guard_top':'316 if c differs from D,H; otherwise0','command_identities':checks,'stack_heads':14,'pop_shifts':16,'push_shifts':14,'discard_shifts':15,'scope':'Source-level and symbolic algebra checks; inherits pinned macro/guard/command contracts. No kernel or internal PA certificate.'}
(H/'source-command-contract.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
