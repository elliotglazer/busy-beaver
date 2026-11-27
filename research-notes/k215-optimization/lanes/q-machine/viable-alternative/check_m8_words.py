"""Exact symbolic selector/count identities for the conditional six-head m8 calculus."""
from pathlib import Path
import json,sys,hashlib
H=Path(__file__).resolve().parent;sys.path.insert(0,str(H.parent));import check_q_pa_words as w
w.M=8
w.heads=lambda D,H,c,d,h:[w.Code('head',(j,D,H,c))for j in range(6,0,-1)]+[w.Code('rho',(D,c,H,d)),w.Code('U',(d,h))]
w.gate=lambda c,D,H:0 if c==D or c==H else w.Code('gate',(c,D,H))
w.POP=[w.AX(0,0,0)]+[w.SHIFT]*10
w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*8+[w.MP(0)]
w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*9+[w.MP(0)]
t,stack,d,h,a,D,Hv,c,b=[w.var(n)for n in('t','stack','d','h','a','D','H','c','b')]
assert w.run(w.POP,(t,w.cons(a,stack),d,h))==(t,stack,0,a)
assert w.run(w.PUSH,(t,stack,d,h))==(0,w.cons(t,stack),0,0)
assert w.run(w.DISCARD,(t,stack,0,0))==(0,stack,0,0)
checks=3
for j in range(1,7):
 word=w.DISCARD+[w.AX(c,D,Hv)]+[w.SHIFT]*(j+1)+w.pops(8-j)
 assert w.run(word,(t,stack,0,0))==(w.heads(D,Hv,c,0,0)[j-1],stack,0,0);checks+=1
assert w.run(w.DISCARD+[w.AX(1,0,0)]+w.pops(9),(t,stack,0,0))==(w.Code('gate',(1,0,0)),stack,0,0);checks+=1
for u in(0,1,w.var('u',positive=True)):
 x=w.var('offset');word=w.DISCARD+([]if u==0 else[w.MP(u)])+[w.AX(b,x,c)]+[w.SHIFT]*8+w.POP
 assert w.run(word,(t,stack,0,0))==(w.Code('rho',(w.add(u,x),b,c,u)),stack,0,0);checks+=1
for ant in(0,1,w.var('positive_antecedent',positive=True)):
 word=[w.SHIFT,w.SHIFT,w.MP(b),w.AX(b,0,0)]+[w.SHIFT]*10
 assert w.run(word,(0,w.cons(ant,w.cons(w.I(ant,b),stack)),0,0))==(None if ant==1 else(b,stack,0,0));checks+=1
assert w.run([w.AX(c,D,Hv)]+[w.SHIFT]*9,(t,stack,d,h))==(w.Code('U',(d,h)),stack,0,t);checks+=1
r={'status':'PASS_M8_SYMBOLIC_COMMAND_COUNTS','identities':checks,'logical_heads':6,'heads_above_saved_top':8,'pop_shifts':10,'push_shifts':8,'discard_shifts':9,'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Exact generic algebra for six logical heads plus rho8 and GEN. Literal source head-content/binding and theory calibration are separate obligations.'}
(H/'m8-command-words.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
