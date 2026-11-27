"""Independent raw-source and command review for Q no-RIGHT; no runtime replay."""
from pathlib import Path
import sys,json,hashlib
sys.dont_write_bytecode=True
REVIEW=Path(__file__).resolve().parent
Q=REVIEW.parent/'q-machine'
sys.path.insert(0,str(REVIEW/'pa196-backend'))
import baseline as pa
sys.path.insert(0,str(Q))
import check_q_pa_words as w
s,sp=pa.s,pa.sp
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source=Q/'no-right-n.sites.json'
assert sha(source)=='afda58bc6dc7c47b469acf7ad4bae90ae7ea27b22fbfef91df83abfbbd99c5b8'
assert sha(Q/'dense-seed-n.sites.json')=='9c57120395491dde9267350a7ca3729ab484afd4b65cd3c04f4f65decc27fe1d'
rows=json.loads(source.read_text());tree=s.tree(rows)
inc=('CI',1);four=((inc,inc),(inc,inc));replacements=0
def one(t):
 global replacements
 if t==four:replacements+=1;return inc
 return t if s.leaf(t) else tuple(one(c) for c in t)
B=sp.serial([one(pa.mac['I']),inc]);assert replacements==1
mac={'a':pa.mac['b'],'b':pa.mac['a'],'c':pa.mac['c'],
     'I':pa.mac['I'],'E':pa.mac['E'],'A':B}
for n in range(4):mac[str(n)]=sp.serial([pa.mac['Z']]+[inc]*n)
patterns=sorted([(pa.flat(t),k) for k,t in mac.items()],key=lambda z:-len(z[0]))
word=pa.flat(tree);at=443;end=3658+len(rows)-len(pa.rows)
forest=[];tokens=[]
while at<end:
 for pattern,k in patterns:
  if at+len(pattern)<=end and word[at:at+len(pattern)]==pattern:
   tokens.append(k);at+=len(pattern)
   if k in ('I','E','A'):
    y=forest.pop();x=forest.pop();forest.append((k,x,y))
   else:forest.append(k)
   break
 else:raise AssertionError(('Unrecognized source macro',at))
assert at==end
A=lambda x,y:('A',x,y)
E=lambda x,y:('E',x,y)
I=lambda x,y:('I',x,y)
a,b,c='a','b','c'
F=E(A('0','0'),'0')
L=E(A(A(a,b),c),A(a,b));P=E(A(a,c),a);R=E(c,b)
expected=[I(L,I(I(P,F),R)),I(P,L),I(R,L),'3',
 I(E(c,a),I(E(c,b),E(a,b))),I(E(a,b),E(A(a,c),A(b,c))),I(E(A('0',a),'0'),'1')]
assert forest==expected
# Reconstruct the entire program from these independently stated seven rows.
def postfix(f):
 if isinstance(f,str):return [f]
 return postfix(f[1])+postfix(f[2])+[f[0]]
independent_tokens=[t for f in expected for t in postfix(f)]
assert tokens==independent_tokens
explicit=sp.apply_closed_splices(pa.tree,{(503,3658):sp.serial([mac[t] for t in tokens])})
explicit=sp.apply_closed_splices(explicit,{(50,131):mac['2']})
assert pa.flat(explicit)==word
assert s.graph_intervals(s.sites(explicit))==s.graph_intervals(rows)==s.graph_arithmetic(rows)[0]
# Also check every unchanged leaf and its CFG targets by explicit relocation.
delta=len(rows)-len(pa.rows);cfg=s.graph_intervals(rows);oldcfg=s.graph_intervals(pa.rows)
def reloc(i):
 if i<=50:return i
 if 131<=i<=503:return i-60
 if i>=3658:return i+delta
 raise AssertionError(('Reference edge enters replaced region',i))
unchanged=0
for i in list(range(50))+list(range(131,503))+list(range(3658,len(pa.rows))):
 j=reloc(i)
 assert rows[j][1:]==pa.rows[i][1:]
 assert cfg[j]==[oldcfg[i][0],[reloc(k) for k in oldcfg[i][1]]]
 unchanged+=1
# Literal arithmetic roles and aliases, using an independent encoding.
pair=lambda x,y:(x+y)*(x+y+1)//2+y
def encode(f,env):
 if isinstance(f,str):return int(f) if f.isdigit() else env[f]
 tag,x,y=f;x,y=encode(x,env),encode(y,env)
 return pair(x,y)+1 if tag=='A' else 4*pair(x,y)+(3 if tag=='E' else 0)
assert encode(A('0','0'),{})==1
assert encode(F,{})==7
assert encode(expected[-1],{'a':0})==148
assert encode(E('0','0'),{})==3
assert encode(I('0','0'),{})==0
for x in range(257):
 assert encode(expected[-1],{'a':x})>=148
# Generic command words use only the independently decoded output count,
# proven nonzero head tags, and the unchanged PA command equations.
def successor(x):return x+1 if isinstance(x,int) else w.Code('successor',(x,))
def different(x,y):
 if x==y:return False
 if isinstance(x,int) and isinstance(y,int):return x!=y
 if isinstance(x,w.Code) and x.kind=='successor' and (y==0 or y==x.args[0]):return True
 if isinstance(y,w.Code) and y.kind=='successor' and (x==0 or x==y.args[0]):return True
 return None
def top(x):
 return encode(expected[-1],{'a':x}) if isinstance(x,int) else w.I(w.Code('head',('P',x)),1)
def gate(c,D,H):
 dc,dh=different(c,D),different(c,H)
 if dc is False or dh is False:return 0
 if dc is True and dh is True:return top(D)
 return w.Code('gate',(c,D,H))
w.M=8
w.heads=lambda D,H,c,d,h:[w.Code('head',(j,D,H,c)) for j in range(6,0,-1)]+[w.Code('rho',(D,c,H,d)),2]
w.gate=gate
w.POP=[w.AX(0,0,0)]+[w.SHIFT]*10
w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*8+[w.MP(0)]
w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*9+[w.MP(0)]
t,st,d,h,D,H,c,z,b=[w.var(n) for n in ('t','st','d','h','D','H','c','z','b')]
assert w.run(w.POP,(t,w.cons(z,st),d,h))==(t,st,0,z)
assert w.run(w.PUSH,(t,st,d,h))==(0,w.cons(t,st),0,0)
assert w.run(w.DISCARD,(t,st,0,0))==(0,st,0,0)
checks=3
for j in range(1,7):
 cmd=w.DISCARD+[w.AX(c,D,H)]+[w.SHIFT]*(j+1)+w.pops(8-j)
 assert w.run(cmd,(t,st,0,0))==(w.heads(D,H,c,0,0)[j-1],st,0,0)
 checks+=1
for x in (0,1,17,w.var('arbitrary_x')):
 cmd=w.DISCARD+[w.AX(successor(x),x,0)]+w.pops(9)
 assert w.run(cmd,(t,st,0,0))==(top(x),st,0,0)
 checks+=1
# Include the literal offset1 boundary, not only offset0 and offset>=2.
for u in (0,1,w.var('u_ge_2',positive=True)):
 x=w.var('offset')
 cmd=w.DISCARD+([] if u==0 else [w.MP(u)])+[w.AX(b,x,c)]+[w.SHIFT]*8+w.POP
 assert w.run(cmd,(t,st,0,0))==(w.Code('rho',(w.add(u,x),b,c,u)),st,0,0)
 checks+=1
for ant in (0,1,w.var('antecedent_ge_2',positive=True)):
 cmd=[w.SHIFT,w.SHIFT,w.MP(b),w.AX(b,0,0)]+[w.SHIFT]*10
 assert w.run(cmd,(0,w.cons(ant,w.cons(w.I(ant,b),st)),0,0))==(None if ant==1 else (b,st,0,0))
 checks+=1
# Restored counter4 does not omit compiled refutations: initial reset then
# a nonempty suffix has minimum code33 under the inherited word coding.
cmdcode=lambda tail:pair(2,pair(0,pair(0,tail)))
assert cmdcode(pair(0,0)+1)==33
report={'status':'PASS_INDEPENDENT_SOURCE_AND_COMMAND_REVIEW',
 'source':str(source),'source_sha256':sha(source),
 'source_builder_sha256':sha(Q/'no_right_n.py'),
 'calibration_sha256':sha(Q/'no-right-n-calibration.txt'),
 'source_metrics':s.metrics(tree),'exact_seven_formulas':expected,
 'decoded_macro_tokens':len(tokens),'unchanged_nonemitter_instructions':unchanged,
 'entire_primitive_word_and_CFG_reconstructed':True,
 'stack_heads_above_saved_top':8,'unconditional_rows':6,
 'output_order_bottom_to_top':['saved_top','dummy2','rho8','N2_forward','N2_left','N2_right','seed3','common_origin','LEFT'],
 'guarded_top':'E(B(0,D),0) -> 1, if c != D and c != H; else0',
 'parameter_roles':{'a':'old_d+x','b':'old_h+y','c':'AX selector'},
 'symbolic_command_checks':checks,
 'pop_shift_count':10,'push_shift_count':8,'discard_shift_count':9,
 'N1_selector':'DISCARD; AX(x+1,x,0); POP^9',
 'rho8_offset_1_boundary_checked':True,
 'aliases':{'term_B00':1,'formula_truth':0,'formula_goal':1,'formula_dummy':2,'E00_seed':3,'relative_false':7,'N1_zero_bridge':148},
 'minimum_reset_then_nonempty_suffix_word':33,
 'scope':'Independent exact source/CFG/command binding only. Parent and physical lane own the least-representative N quotient comparison. No duplicate native runtime/startup checks; no kernel or internal-PA proof claim.'}
(REVIEW/'q-no-right-independent-review.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ('exact_seven_formulas','output_order_bottom_to_top')},indent=2))
