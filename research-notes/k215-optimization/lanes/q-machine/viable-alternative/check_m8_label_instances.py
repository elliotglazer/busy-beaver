"""Exact m8 extraction under each direct h5 source-field assignment."""
from pathlib import Path
import sys,json,hashlib
H=Path(__file__).resolve().parent;sys.path.insert(0,str(H.parent));import check_q_pa_words as w
w.M=8
w.POP=[w.AX(0,0,0)]+[w.SHIFT]*10
w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*8+[w.MP(0)]
w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*9+[w.MP(0)]
w.gate=lambda c,D,H:0 if c==D or c==H else w.Code('gate',(c,D,H))
i,j,t,stack=[w.var(s)for s in['i','j','t','stack']];results=[]
for free,bound,orientation in[('b','a',0),('b','a',1),('a','c',0),('a','c',1),('c','a',0),('c','b',0)]:
 assert free!=bound
 def heads(D,H,c,d,h):
  env={'a':H,'b':D,'c':c};out=[w.Code('head',(k,D,H,c))for k in range(6,0,-1)]
  out[1]=w.Code('head',(5,env[free],env[bound],orientation));return out+[w.Code('rho',(D,c,H,d)),w.Code('U',(d,h))]
 w.heads=heads
 for x,y in[(i,j),(i,i),(0,0),(1,0)]:
  env={'a':0,'b':0,'c':0};env[free]=x;env[bound]=y
  word=w.DISCARD+[w.AX(env['c'],env['b'],env['a'])]+[w.SHIFT]*3+w.pops(6)
  assert w.run(word,(t,stack,0,0))==(w.Code('head',(5,x,y,orientation)),stack,0,0)
 results.append({'free':free,'bound':bound,'orientation':orientation,'symbolic_and_coincident_cases':4})
r={'status':'PASS_DIRECT_INSTANCE_EXTRACTION','cases':24,'results':results,'scope':'Symbolic m8 command algebra extracts the h5 instance with exactly the requested free/bound numeric fields, including coincident numeric values. No raw-E alpha conversion or input restriction; unused field set0. Formula orientation equivalence uses the separately reviewed implication-exchange adapter.'}
(H/'m8-label6/command-instance-check.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({'status':r['status'],'cases':r['cases']}))
