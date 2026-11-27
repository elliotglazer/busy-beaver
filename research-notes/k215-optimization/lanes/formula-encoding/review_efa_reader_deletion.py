"""Independent reader-only EFA source and m21 contract review."""
from pathlib import Path
import sys,json,hashlib
sys.dont_write_bytecode=True
REVIEW=Path(__file__).resolve().parent;L=REVIEW.parent
sys.path.insert(0,str(REVIEW/'pa196-backend'));import baseline as base
sys.path.insert(0,str(L/'q-machine'));import check_q_pa_words as w
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
old=L/'efa-runtime/efa-native-pa-safe.sites.json'
new=L/'emitter-sharing/horn-rho-deletion/efa-readers-only-local.sites.json'
assert sha(old)=='01ee9cce7fc4c6136de62b127ac9b84661b087e948b52b31fdb20566117c7ccb'
assert sha(new)=='da2ed7466a381f0d4aeea8630b7552d0dfcd6e3c96cff11522aeabfe482823bc'
r0=json.loads(old.read_text());r1=json.loads(new.read_text());s=base.s
g0=s.graph_intervals(r0);g1=s.graph_intervals(r1);gr=s.graph_intervals(base.rows)
assert g1==s.graph_arithmetic(r1)[0]
def loc(i):
 if i<=71:return i
 assert i>=443
 return i-344
outside=0
for i in list(range(71))+list(range(443,len(r0))):
 j=loc(i)
 assert r1[j][1:]==r0[i][1:]
 assert g1[j]==[g0[i][0],[loc(d)for d in g0[i][1]]]
 outside+=1
for ref,target in((131,71),(224,85)):
 for k in range(14):
  op,ds=gr[ref+k]
  assert g1[target+k]==[op,[target+d-ref for d in ds]]
assert base.flat(s.tree(r1))==base.flat(s.tree(r0))[:71]+base.flat(base.tree)[131:145]+base.flat(base.tree)[224:238]+base.flat(s.tree(r0))[443:]
assert len(r1)==7099 and outside==7071
# Existing exact EFA source review supplies the unchanged twenty Horn rows.
prior=L/'efa-machine/native-pa-safe-review.json';prior_data=json.loads(prior.read_text())
assert prior_data['source_sha256']==sha(old) and prior_data['independently_reconstructed_rows']==21
assert prior_data['before_guard_top']==7324
n,m,bridge=20,21,7324
w.heads=lambda D,H,c,d,h:[w.Code('head',(j,D,H,c))for j in range(n,0,-1)]+[2]
w.gate=lambda c,D,H:0 if c==D or c==H else bridge if all(isinstance(v,int)for v in(c,D,H))else w.Code('gate',(c,D,H))
w.POP=[w.AX(0,0,0)]+[w.SHIFT]*23
w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*21+[w.MP(0)]
w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*22+[w.MP(0)]
t,st,d,h,z,D,H,c,b=[w.var(x)for x in('t','st','d','h','z','D','H','c','b')]
assert w.run(w.POP,(t,w.cons(z,st),d,h))==(t,st,0,z)
assert w.run(w.PUSH,(t,st,d,h))==(0,w.cons(t,st),0,0)
assert w.run(w.DISCARD,(t,st,0,0))==(0,st,0,0)
for j in range(1,21):
 cmd=w.DISCARD+[w.AX(c,D,H)]+[w.SHIFT]*(j+1)+w.pops(21-j)
 assert w.run(cmd,(t,st,0,0))==(w.heads(D,H,c,0,0)[j-1],st,0,0)
assert w.run(w.DISCARD+[w.AX(1,0,0)]+w.pops(22),(t,st,0,0))==(7324,st,0,0)
for ant in(0,1,w.var('ant_ge_2',True)):
 cmd=[w.SHIFT,w.SHIFT,w.MP(b),w.AX(b,0,0)]+[w.SHIFT]*23
 assert w.run(cmd,(0,w.cons(ant,w.cons(w.I(ant,b),st)),0,0))==(None if ant==1 else(b,st,0,0))
metrics=s.metrics(s.tree(r1))
bad=[{'site':i,'path':p,'op':[op,arg]}for i,(p,op,arg)in enumerate(r1)if '0000000'in p]
report={'status':'PASS_EFA_READER_ONLY_SOURCE_AND_COMMAND_REVIEW','source':str(new),'source_sha256':sha(new),'previous_source_sha256':sha(old),'prior_exact_row_review':str(prior),'prior_exact_row_review_sha256':sha(prior),'metrics':metrics,'removed_instructions':344,'all_7071_outside_instructions_and_CFG_preserved':True,'all_28_reader_Bound_rows_including_exit_ports_preserved':True,'full_primitive_word_verified':True,'unchanged_Horn_rows':20,'unchanged_guarded_bridge':7324,'stack':'[A20,...,A1,2,old_top] ++ old_stack','stack_heads':21,'symbolic_command_checks':27,'pop_shifts':23,'push_shifts':21,'discard_shifts':22,'bridge_word':'DISCARD; AX(1,0,0); POP^22','read_contract':'Starting top2 and stack[old_top]++tail, readH then readD keeps top and stack, consumes y then x, updates H=old_h+y,D=old_d+x, preserves selector, and restores clean scratch6/7.','zero_and_arbitrary_input_cases':'Only I(0,0)=0 aliases a constructor with true0. All equality atoms are3 mod4, dummy2 is not an implication. Successful MP with major0 forces both antecedent and consequent0; failed MP returns true0. Positive I majors decode uniquely. Under the least-Horn valuation all t/h/stack entries stay true; arbitrary numeric commands and parameter codes therefore cannot cause t+h=1 when the old target29 is unprovable. Terms C(0,0)=0 and all unused term-code interpretations are unchanged.','calibration':'All20 frozen Horn schemas and bridge survive, and AX/MP compilation uses the checked m21 words alone. No K/S, rho8 or generalization lemma is consumed. Conversely least-Horn truth plus true0/dummy2 proves all command paths sound.','remaining_long_zero_paths':bad,'allocation_ready':metrics['maximum_zero_run']<=6,'scope':'Independent exact source/CFG/reader/command and conventional refutation comparison. No native allocation/runtime/startup or new kernel/internal-PA proof.'}
(REVIEW/'efa-reader-only-independent-review.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k not in('zero_and_arbitrary_input_cases','calibration')},indent=2))
