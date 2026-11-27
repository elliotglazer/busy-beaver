from pathlib import Path
import sys,json,hashlib
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parents[1];sys.path.insert(0,str(L/'q-machine'));import check_q_pa_words as w
source=H/'efa19-identity25.sites.json';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(source)=='f49f470d3d4c00cd00d02760b77f3bdce89cd96edb6512a8f4e64f74eaca3ebc'
order=[10]+list(range(5))+list(range(6,10))+list(range(11,20));assert len(order)==19 and 5 not in order
w.heads=lambda D,H,c,d,h:[w.Code('head',(j,D,H,c))for j in reversed(order)]+[2]
w.gate=lambda c,D,H:0 if c==D or c==H else 7324 if all(isinstance(v,int)for v in(c,D,H))else w.Code('gate',(c,D,H))
w.POP=[w.AX(0,0,0)]+[w.SHIFT]*22
w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*20+[w.MP(0)]
w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*21+[w.MP(0)]
t,st,d,h,z,D,Hh,c,b=[w.var(x)for x in('t','st','d','h','z','D','H','c','b')]
assert w.run(w.POP,(t,w.cons(z,st),d,h))==(t,st,0,z)
assert w.run(w.PUSH,(t,st,d,h))==(0,w.cons(t,st),0,0)
assert w.run(w.DISCARD,(t,st,0,0))==(0,st,0,0)
inverse={};checks=3
for original in order:
 j=19-order.index(original);inverse[original]=j
 word=w.DISCARD+[w.AX(c,D,Hh)]+[w.SHIFT]*(j+1)+w.pops(20-j)
 assert w.run(word,(t,st,0,0))==(w.Code('head',(original,D,Hh,c)),st,0,0);checks+=1
assert w.run(w.DISCARD+[w.AX(1,0,0)]+w.pops(21),(t,st,0,0))==(7324,st,0,0);checks+=1
for ant in(0,1,w.var('antecedent_ge_2',True)):
 word=[w.SHIFT,w.SHIFT,w.MP(b),w.AX(b,0,0)]+[w.SHIFT]*22
 assert w.run(word,(0,w.cons(ant,w.cons(w.I(ant,b),st)),0,0))==(None if ant==1 else(b,st,0,0));checks+=1
r={'status':'EXACT_M20_COMMAND_IDENTITIES_PASS','source_sha256':sha(source),'identity_constant':25,'remaining_old_schema_order':order,'stack_heads':20,'symbolic_word_checks':checks,'pop_shifts':22,'push_shifts':20,'discard_shifts':21,'bridge_selector':'DISCARD; AX(1,0,0); POP^21','inverse_original_row_to_top_counted_head':inverse,'missing_row5':'Recovered by the separately checked three-AX/two-MP eta derivation','scope':'Abstract command identities with retained initial dummy2 and original guarded target59-to1 bridge. Exact rewritten-schema binding is in identity25-price.json; head labels now denote those J25 schemas. The abstract selector proof depends only on their unchanged output tags and count.'}
(H/'identity25-command-contract.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
