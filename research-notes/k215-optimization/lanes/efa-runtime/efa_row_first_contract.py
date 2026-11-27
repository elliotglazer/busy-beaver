"""Exact reordered EFA source and inverse-selector contract."""
from pathlib import Path
import sys,json,hashlib,importlib.util
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;L=HERE.parent;OUT=HERE/'row-first'
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
sys.path.insert(0,str(L/'q-machine'));import check_q_pa_words as w
spec=importlib.util.spec_from_file_location('efa_builder',HERE/'efa_pa_driver.py');b=importlib.util.module_from_spec(spec);spec.loader.exec_module(b)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
source=OUT/'first-10-open-bad-fragment.sites.json'
assert sha(source)=='4ba97fe587cc2e52759f8763a62d4fa7b5b6433758e1c230d72c04a2bf11566b'
rows=json.loads(source.read_text());tree=e.s.tree(rows)
basefile=L/'emitter-sharing/horn-rho-deletion/efa-readers-only-local.sites.json'
assert sha(basefile)=='da2ed7466a381f0d4aeea8630b7552d0dfcd6e3c96cff11522aeabfe482823bc'
base=e.s.tree(json.loads(basefile.read_text()));order=[10]+list(range(10))+list(range(11,20))
end=3658+len(rows)-len(e.rows)
tokens=[t for j in order+[20]for t in b.tokens(b.axioms[j])]
expected=e.sp.apply_closed_splices(base,{(99,end):e.sp.serial([b.mac[t]for t in tokens])})
assert e.flat(tree)==e.flat(expected)
assert e.s.graph_intervals(rows)==e.s.graph_intervals(e.s.sites(expected))==e.s.graph_arithmetic(rows)[0]
assert e.flat(tree)[:99]==e.flat(base)[:99] and e.flat(tree)[end:]==e.flat(base)[end:]
w.heads=lambda D,H,c,d,h:[w.Code('head',(j,D,H,c))for j in reversed(order)]+[2]
w.gate=lambda c,D,H:0 if c==D or c==H else 7324 if all(isinstance(v,int)for v in(c,D,H))else w.Code('gate',(c,D,H))
w.POP=[w.AX(0,0,0)]+[w.SHIFT]*23
w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*21+[w.MP(0)]
w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*22+[w.MP(0)]
t,st,d,h,z,D,H,c,bval=[w.var(x)for x in('t','st','d','h','z','D','H','c','bval')]
assert w.run(w.POP,(t,w.cons(z,st),d,h))==(t,st,0,z)
assert w.run(w.PUSH,(t,st,d,h))==(0,w.cons(t,st),0,0)
assert w.run(w.DISCARD,(t,st,0,0))==(0,st,0,0)
inverse={}
for original in range(20):
 j=20-order.index(original);inverse[original]=j
 word=w.DISCARD+[w.AX(c,D,H)]+[w.SHIFT]*(j+1)+w.pops(21-j)
 assert w.run(word,(t,st,0,0))==(w.Code('head',(original,D,H,c)),st,0,0)
assert w.run(w.DISCARD+[w.AX(1,0,0)]+w.pops(22),(t,st,0,0))==(7324,st,0,0)
for ant in(0,1,w.var('antecedent_ge_2',True)):
 word=[w.SHIFT,w.SHIFT,w.MP(bval),w.AX(bval,0,0)]+[w.SHIFT]*23
 assert w.run(word,(0,w.cons(ant,w.cons(w.I(ant,bval),st)),0,0))==(None if ant==1 else(bval,st,0,0))
boot=json.loads((L/'q-machine/pa-q-first-ax-bootstrap.json').read_text());bits=''.join(str(int(i in boot['final_frame']['relative_ones']))for i in range(77))
assert [i for i,(path,_,_)in enumerate(rows)if bits.startswith(path)]==[50]
r={'status':'PASS_EXACT_REORDERED_EFA_SOURCE_AND_INVERSE_SELECTORS','source':str(source),'source_sha256':sha(source),'metrics':e.s.metrics(tree),'frozen20_schema_sha256':sha(L/'efa-machine/efa-sum-formulas.json'),'emission_order_original_zero_based_rows':order,'bridge_still_last':True,'inverse_original_row_to_top_counted_head':inverse,'symbolic_word_checks':27,'stack_heads':21,'pop_shifts':23,'push_shifts':21,'discard_shifts':22,'bridge_selector':'DISCARD; AX(1,0,0); POP^22','all_twenty_rows_and_bridge_exact_word_and_CFG':True,'initial_reader_prefix_and_final_guard_unchanged':True,'candidate_first_AX_path':rows[50][0],'reference_startup_tape_uniquely_admits_candidate_ordinal50':True,'scope':'No change to the twenty Horn schemas, term/formula coding or proof-search meaning. Only row order and removal of unused rho8 output; source/command proof only, native checks separate.'}
(OUT/'reordered-source-contract.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
