"""Independent exact source review for prefix-seed Q variant, no native replay."""
from pathlib import Path
import sys,json,hashlib
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;Q=HERE.parent/'q-machine'
sys.path.insert(0,str(HERE/'pa196-backend'));import baseline as e
sys.path.insert(0,str(Q));import check_q_pa_words as w
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source=Q/'prefix-seed-n.sites.json';assert sha(source)=='d314395efe4bad1a6bba13e8de4976f3839522f7c50706c7fafb58d73df7bdc2'
rows=json.loads(source.read_text());tree=e.s.tree(rows);s,sp=e.s,e.sp
inc=('CI',1);four=((inc,inc),(inc,inc));count=0
def one(t):
 global count
 if t==four:count+=1;return inc
 return t if s.leaf(t)else tuple(one(x)for x in t)
mac={'a':e.mac['b'],'b':e.mac['a'],'c':e.mac['c'],'I':e.mac['I'],'E':e.mac['E'],'A':sp.serial([one(e.mac['I']),inc])};assert count==1
for n in range(4):mac[str(n)]=sp.serial([e.mac['Z']]+[inc]*n)
patterns=sorted([(e.flat(t),k)for k,t in mac.items()],key=lambda x:-len(x[0]))
word=e.flat(tree);at=444;end=3658+len(rows)-len(e.rows);forest=[];tokens=[]
while at<end:
 for pattern,k in patterns:
  if at+len(pattern)<=end and word[at:at+len(pattern)]==pattern:
   tokens.append(k);at+=len(pattern)
   if k in('I','E','A'):y=forest.pop();x=forest.pop();forest.append((k,x,y))
   else:forest.append(k)
   break
 else:raise AssertionError(('unrecognized source macro',at))
assert at==end
A=lambda x,y:('A',x,y);E=lambda x,y:('E',x,y);I=lambda x,y:('I',x,y)
a,b,c='a','b','c';left=E(A(A(a,b),c),A(a,b));member=E(A(a,c),a);right=E(c,b)
expected=[I(left,I(I(member,'1'),right)),I(member,left),I(right,left),I(E(c,a),I(E(c,b),E(a,b))),I(E(a,b),E(A(a,c),A(b,c))),I(E(A('0',a),'0'),'1')]
assert forest==expected
explicit=sp.apply_closed_splices(e.tree,{(503,3658):sp.serial([mac[t]for t in tokens])})
explicit=sp.apply_closed_splices(explicit,{(50,131):mac['3']})
assert e.flat(explicit)==word
cfg=s.graph_intervals(rows);oldcfg=s.graph_intervals(e.rows)
assert cfg==s.graph_intervals(s.sites(explicit))==s.graph_arithmetic(rows)[0]
delta=len(rows)-len(e.rows)
def pos(i):
 if i<=50:return i
 if 131<=i<=503:return i-59
 assert i>=3658;return i+delta
outside=0
for i in list(range(50))+list(range(131,503))+list(range(3658,len(e.rows))):
 assert rows[pos(i)][1:]==e.rows[i][1:]
 assert cfg[pos(i)]==[oldcfg[i][0],[pos(d)for d in oldcfg[i][1]]];outside+=1
# Constant3 is exactly the old closed push-zero macro followed by3 increments.
assert word[50:72]==e.flat(mac['3']) and len(e.flat(mac['3']))==22
# Original five nonconstant rows + the guard; deleted only the old standalone seed.
old=json.loads((HERE/'q200-independent-review.json').read_text())
assert json.loads(json.dumps(expected))==old['exact_seven_formulas'][:3]+old['exact_seven_formulas'][4:]
pair=lambda x,y:(x+y)*(x+y+1)//2+y
def enc(f,env):
 if isinstance(f,str):return int(f)if f.isdigit()else env[f]
 tag,x,y=f;x,y=enc(x,env),enc(y,env)
 return pair(x,y)+1 if tag=='A'else 4*pair(x,y)+(3 if tag=='E'else 0)
assert enc(E('0','0'),{})==3 and enc(expected[-1],{'a':0})==148
# Independent exact abstract command parameterization.
def successor(x):return x+1 if isinstance(x,int)else w.Code('successor',(x,))
def neq(x,y):
 if x==y:return False
 if isinstance(x,int)and isinstance(y,int):return True
 if isinstance(x,w.Code)and x.kind=='successor'and(y==0 or y==x.args[0]):return True
 if isinstance(y,w.Code)and y.kind=='successor'and(x==0 or x==y.args[0]):return True
 return None
def top(x):return enc(expected[-1],{'a':x})if isinstance(x,int)else w.I(w.Code('head',('P',x)),1)
def gate(c,D,H):
 u,v=neq(c,D),neq(c,H)
 if u is False or v is False:return 0
 if u is True and v is True:return top(D)
 return w.Code('gate',(c,D,H))
w.heads=lambda D,H,c,d,h:[w.Code('head',(j,D,H,c))for j in range(5,0,-1)]+[w.Code('rho',(D,c,H,d)),3]
w.gate=gate;w.POP=[w.AX(0,0,0)]+[w.SHIFT]*9;w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*7+[w.MP(0)];w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*8+[w.MP(0)]
t,st,d,h,z,D,H,c,b=[w.var(x)for x in('t','st','d','h','z','D','H','c','b')]
assert w.run(w.POP,(t,w.cons(z,st),d,h))==(t,st,0,z)
assert w.run(w.PUSH,(t,st,d,h))==(0,w.cons(t,st),0,0)
assert w.run(w.DISCARD,(t,st,0,0))==(0,st,0,0)
for j in range(1,6):
 assert w.run(w.DISCARD+[w.AX(c,D,H)]+[w.SHIFT]*(j+1)+w.pops(7-j),(t,st,0,0))==(w.heads(D,H,c,0,0)[j-1],st,0,0)
assert w.run(w.DISCARD+[w.AX(0,0,0)]+[w.SHIFT]*8,(t,st,0,0))==(3,st,0,0)
for x in(0,1,17,w.var('arbitrary_x')):
 assert w.run(w.DISCARD+[w.AX(successor(x),x,0)]+w.pops(8),(t,st,0,0))==(top(x),st,0,0)
for u in(0,1,w.var('u_ge_2',True)):
 x=w.var('offset');cmd=w.DISCARD+([]if u==0 else[w.MP(u)])+[w.AX(b,x,c)]+[w.SHIFT]*7+w.POP
 assert w.run(cmd,(t,st,0,0))==(w.Code('rho',(w.add(u,x),b,c,u)),st,0,0)
for ant in(0,1,w.var('ant_ge_2',True)):
 cmd=[w.SHIFT,w.SHIFT,w.MP(b),w.AX(b,0,0)]+[w.SHIFT]*9
 assert w.run(cmd,(0,w.cons(ant,w.cons(w.I(ant,b),st)),0,0))==(None if ant==1 else(b,st,0,0))
report={'status':'PASS_INDEPENDENT_PREFIX_SEED_SOURCE_REVIEW','source_sha256':sha(source),'source_metrics':s.metrics(tree),'exact_six_rows':expected,'decoded_macro_tokens':len(tokens),'entire_word_and_both_CFGs_reconstructed':True,'unchanged_outer_instructions':outside,'initial_constant3_span':[50,72],'old_constant2_replaced_by_actual_E00_seed3':True,'deleted_only_later_seed_row':True,'stack_heads':7,'word_checks':19,'pop_shifts':9,'push_shifts':7,'discard_shifts':8,'seed_selector':'DISCARD; AX(0,0,0); Shift^8','N1_selector':'DISCARD; AX(x+1,x,0); POP^8','scope':'Source/command audit only. Physical lane owns finite-refutation math; new native/startup checks remain separate.'}
(HERE/'prefix-seed-independent-source-review.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k!='exact_six_rows'},indent=2))
