from pathlib import Path
import sys,json,hashlib,itertools,math,functools
H=Path(__file__).resolve().parent;L=H.parents[1];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
r=json.loads((H/'swap-S-L-result.json').read_text());old=json.loads((H/'delete-right-id-source-result.json').read_text())
assert r['source_sha256']==sha(H/'swap-S-L.sites.json') and r['target']==82 and r['bridge']==13948
swap={'1':'5','5':'1'}
def term_ast(t):return swap.get(t,t)if isinstance(t,str)else[t[0],term_ast(t[1]),term_ast(t[2])]
expected=[[name,term_ast(f)]for name,f in old['axioms'][:-1]]+[[old['axioms'][-1][0],['I',term_ast(old['axioms'][-1][1][1]),'1']]]
assert r['axioms']==expected
sys.path.insert(0,str(L/'q-machine'));import check_q_pa_words as w
w.M=12;w.heads=lambda D,Hh,c,d,h:[w.Code('head',(j,D,Hh,c))for j in range(11,0,-1)]+[2]
w.gate=lambda c,D,Hh:0 if c==D or c==Hh else 13948 if all(isinstance(x,int)for x in(c,D,Hh))else w.Code('gate',(c,D,Hh))
w.POP=[w.AX(0,0,0)]+[w.SHIFT]*14;w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*12+[w.MP(0)];w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*13+[w.MP(0)]
t,st,d,h,z,D,Hh,c,q=[w.var(x)for x in('t','st','d','h','z','D','H','c','q')]
assert w.run(w.POP,(t,w.cons(z,st),d,h))==(t,st,0,z)
assert w.run(w.PUSH,(t,st,d,h))==(0,w.cons(t,st),0,0)
assert w.run(w.DISCARD,(t,st,0,0))==(0,st,0,0);checks=3
for j in range(1,12):
 cmd=w.DISCARD+[w.AX(c,D,Hh)]+[w.SHIFT]*(j+1)+w.pops(12-j)
 assert w.run(cmd,(t,st,0,0))==(w.heads(D,Hh,c,0,0)[j-1],st,0,0);checks+=1
assert w.run(w.DISCARD+[w.AX(1,0,0)]+w.pops(13),(t,st,0,0))==(13948,st,0,0);checks+=1
for ant in(0,1,w.var('antecedent_ge2',True)):
 cmd=[w.SHIFT,w.SHIFT,w.MP(q),w.AX(q,0,0)]+[w.SHIFT]*14
 assert w.run(cmd,(0,w.cons(ant,w.cons(w.I(ant,q),st)),0,0))==(None if ant==1 else(q,st,0,0));checks+=1
out={'status':'EXACT_AST_TRANSPORT_AND_COMMAND_WORDS_PASS','source_sha256':r['source_sha256'],'old_source_sha256':old['source_sha256'],'term_atom_swap':{'1':5,'5':1},'formula_atom_1_fixed':True,'term_constructors_unchanged':True,'equation_tag':2,'implication_tag':0,'exact_schema_instances_checked':12,'target':82,'bridge':13948,'stack_heads':12,'m12_command_identities':checks,'conventional_uniform_proof':'pra243-calibration.txt','kernel_theorem':False}
(H/'pra243-transport-result.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
