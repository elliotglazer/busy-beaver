from pathlib import Path
import sys,json,time,hashlib,itertools
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent.parent
sys.path[:0]=[str(L/'pra-runtime'),str(L/'q-machine'),str(L/'formula-encoding')]
import pra_pa_driver as p
import check_q_pa_words as w
import binary_parser_core as core
s,sp,e=p.s,p.sp,p.e
parent=L/'pra-machine/pra-equation-tag2.sites.json';data=parent.read_bytes();assert hashlib.sha256(data).hexdigest()=='8e5ba4b8cdc859fe62a173dfe7f0e36e2926ed17986e7e6b3bb3619a683e5118'
base=s.tree(json.loads(data));oldrows=s.sites(base);og=s.graph_intervals(oldrows);oldmac=dict(p.mac);oldmac['E']=oldmac['R']
inc=('CI',1);four=((inc,inc),(inc,inc));changes=0
def half(t):
 global changes
 if t==four:changes+=1;return(inc,inc)
 return t if s.leaf(t)else tuple(half(c)for c in t)
pair2=half(oldmac['I']);assert changes==1
mac=dict(oldmac);mac['I']=pair2;mac['E']=sp.serial([pair2,inc,inc,inc]);seed=sp.serial([e.mac['Z'],inc,inc,inc])
tokens=[x for _,f in p.axioms for x in p.tokens(f)];assert e.flat(base)[99:4006]==sum((e.flat(oldmac[t])for t in tokens),())
assert e.flat(base)[50:71]==e.flat(oldmac['2']) and e.flat(base)[4081:4108]==e.flat(oldmac['I'])
emitter=p.balance([mac[t]for t in tokens]);edits={(50,71):seed,(99,4006):emitter,(4081,4108):pair2}
def mapped(i):
 delta=0
 for(lo,hi),q in sorted(edits.items()):
  if i<lo:break
  if i<hi:assert i==lo,(i,lo,hi);return i+delta
  delta+=sp.size(q)-(hi-lo)
 return i+delta
initial=sp.apply_closed_splices(base,edits);lo=mapped(99);hi=lo+sp.size(emitter);e.mac=mac;start=time.monotonic();new=p.optimize(initial,lo,hi,tokens,width=1,zero_bound=6);rows=s.sites(new);ng=s.graph_intervals(rows)
assert ng==s.graph_arithmetic(rows)[0] and e.flat(new)==e.flat(initial);assert ng==s.graph_intervals(s.sites(initial))
checked=0
for i in range(len(oldrows)):
 if any(a<=i<b for a,b in edits):continue
 j=mapped(i);assert rows[j][1:]==oldrows[i][1:];assert ng[j]==[og[i][0],[mapped(v)for v in og[i][1]]];checked+=1
pair=lambda a,b:(a+b)*(a+b+1)//2+b
cases=0
for a,b in itertools.product(range(5),repeat=2):
 for name,k,off in [('I',2,0),('E',2,3),('C',4,0),('P',4,3),('R',4,2)]:
  before=[13,b,pair(a,9),23,29,31,0,0,37];after,_=core.execute(mac[name],before,100000)
  assert after==[13,k*pair(a,b)+off,9,23,29,31,0,0,37],(name,a,b,after);cases+=1
w.M=13
w.residues=lambda a:({a%2}if isinstance(a,int)else{0}if a.kind in('I','rho','gate')else{0,1})
w.heads=lambda D,H,c,d,h:[w.Code('head',(j,D,H,c))for j in range(12,0,-1)]+[3]
w.gate=lambda c,D,H:0 if c==D or c==H else 74 if all(isinstance(x,int)for x in(c,D,H))else w.Code('gate',(c,D,H))
w.POP=[w.AX(0,0,0)]+[w.SHIFT]*15;w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*13+[w.MP(0)];w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*14+[w.MP(0)]
t,st,d,h,z,D,Hh,c,q=[w.var(x)for x in('t','st','d','h','z','D','H','c','q')]
assert w.run(w.POP,(t,w.cons(z,st),d,h))==(t,st,0,z)
assert w.run(w.PUSH,(t,st,d,h))==(0,w.cons(t,st),0,0)
assert w.run(w.DISCARD,(t,st,0,0))==(0,st,0,0)
for j in range(1,13):
 cmd=w.DISCARD+[w.AX(c,D,Hh)]+[w.SHIFT]*(j+1)+w.pops(13-j);assert w.run(cmd,(t,st,0,0))==(w.heads(D,Hh,c,0,0)[j-1],st,0,0)
assert w.run(w.DISCARD+[w.AX(1,0,0)]+w.pops(14),(t,st,0,0))==(74,st,0,0)
for ant in(0,1,w.var('ant_ge2',True)):
 cmd=[w.SHIFT,w.SHIFT,w.MP(q),w.AX(q,0,0)]+[w.SHIFT]*15;assert w.run(cmd,(0,w.cons(ant,w.cons(w.I(ant,q),st)),0,0))==(None if ant==1 else(q,st,0,0))
raw=s.compact(rows);out=H/'pra-binary-formula.sites.json';out.write_bytes(raw);bad=[i for i,(path,op,arg)in enumerate(rows)if op=='CI'and arg==1 and path.endswith('000000')]
r={'status':'FORMULA_BINARY_SOURCE_PRICE_ONLY','parent_sha256':hashlib.sha256(data).hexdigest(),'source':str(out),'source_sha256':hashlib.sha256(raw).hexdigest(),'old_metrics':s.metrics(base),'new_metrics':s.metrics(new),'raw_metrics':s.metrics(initial),'seconds':time.monotonic()-start,'new_emitter_span':[lo,hi],'old_edits':[list(x)for x in edits],'preserved_outside_CFG_rows':checked,'formula_I':'2*pair','formula_E':'2*pair+3','term_tags_unchanged':True,'seed':3,'target':7,'bridge':74,'m13_command_checks':19,'full_register_constructor_cases':cases,'CI1_bad':bad,'startup_ordinal50_path':rows[50][0],'allocated':False}
(H/'binary-formula-result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r),flush=True)

