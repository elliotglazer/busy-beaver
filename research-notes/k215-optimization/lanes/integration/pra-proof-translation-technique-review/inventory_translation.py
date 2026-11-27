"""Small static source inventory for a PRA-verifiable native refutation translator."""
from pathlib import Path
import ast,json,hashlib,time
SELF=Path(__file__).resolve();OUT=SELF.parent;ROOT=OUT.parents[2];START=time.monotonic()
PDF=Path(r'C:\Users\glaze\Downloads\NF_metamathematics.pdf')
paths=[
'lanes/k-schema/viable-alternative/build_native_recursive_example.py',
'lanes/logical-basis/bb195-metatheory/native-atom-alpha.py',
'lanes/equality-seed/full-q-n-calculus/build_native_c2_gamma1_outer_alpha.py',
'lanes/logical-basis/bb195-metatheory/check-native-library-q218.py',
'lanes/equality-seed/full-q-n-calculus/review_native_implication_transport.py',
'lanes/k-schema/viable-alternative/r-only-recursive-alpha-construction.txt',
'lanes/k-schema/viable-alternative/r-only-positive-frontend-normalization.txt',
'lanes/k-schema/viable-alternative/capture-safe-substitution-bounded-history.txt',
'lanes/k-schema/viable-alternative/uniform-universal-instantiation.txt',
'lanes/k-schema/viable-alternative/uniform-ui-current-label-addendum.txt',
'lanes/k-schema/viable-alternative/ordinary-q-hilbert-native-rule-inventory.txt',
'lanes/logical-basis/bb195-metatheory/ordinary-q-proof-code-alignment.txt',
'lanes/logical-basis/bb195-metatheory/uniform-native-emitter-delta0.txt',
'lanes/logical-basis/bb195-metatheory/native-alpha-proof-numeral-size.txt',
'lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json',
'lanes/k-schema/viable-alternative/native-r-only-local-library.json',
'lanes/logical-basis/bb195-metatheory/native-r-only-library-q218.json',
'lanes/q-machine/viable-alternative/q218-uniform-selector-correctness.txt',
'lanes/k-schema/viable-alternative/full-x0-remaining-obligation-ledger.txt',
'lanes/integration/q-old-output-pt-support/native-old-output-pt-support-certificate.json',
'lanes/integration/q-old-output-pt-support/producer-check.json',
'lanes/integration/q-old-side-next-source-intake/source-intake-v3.json']
inputs={};static={}
interesting={'numeral','labs','fv','ht','subst','enc','recursive','Vac','Transport','Alpha','align_one','inst','node','call','mp','gen','export','required','check','new_gate'}
for rel in paths:
 raw=(ROOT/rel).read_bytes();entry={'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}
 if rel.endswith('.py'):
  tree=ast.parse(raw.decode('utf-8-sig'))
  entry['function_locations']={x.name:{'line':x.lineno,'end_line':x.end_lineno}for x in tree.body if isinstance(x,(ast.FunctionDef,ast.AsyncFunctionDef))and x.name in interesting}
  static[rel]={'while_sites':[{'line':x.lineno,'condition':ast.unparse(x.test)}for x in ast.walk(tree)if isinstance(x,ast.While)],'dynamic_code_sites':[{'line':x.lineno,'operation':x.func.id}for x in ast.walk(tree)if isinstance(x,ast.Call)and isinstance(x.func,ast.Name)and x.func.id in ('exec','eval')],'next_sites':[x.lineno for x in ast.walk(tree)if isinstance(x,ast.Call)and isinstance(x.func,ast.Name)and x.func.id=='next']}
 if rel.endswith('.json'):
  d=json.loads(raw)
  if isinstance(d.get('terms'),list):entry['terms']=len(d['terms'])
  if isinstance(d.get('templates'),list):entry['templates']=len(d['templates'])
  if 'status'in d:entry['recorded_status']=d['status']
 inputs[rel]=entry
raw=PDF.read_bytes();pdf={'path':str(PDF),'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'pages_read':[17,18],'section':'6.2, The arithmetic metatheory','scope':'Methodological reading only. No NF/NFU result is used as a theorem premise.'}
report={'status':'STATIC_SOURCE_REVIEW_AND_PLAN_ONLY','reviewer_sha256':hashlib.sha256(SELF.read_bytes()).hexdigest(),'pdf':pdf,'inputs':inputs,'static_python_observations':static,'main_finding':'Existing code emits concrete instances of mutually recursive Vac/Transport/Alpha. Neither concrete native replays nor conventional recursion notes are a PRA proof of all-input totality and correctness. Next reusable formula-level obligation is the uniform closed binder-transport proof producer, supported by fixed-library guarded instantiation and append correctness.','next_contract':{'syntax':'Positive decorated F/R/I/Q with positive object labels; source logical equality expanded separately, no primitive E in traversed formulas.','Vac':'z not in FV(A) implies Prf_N(V(A,z), enc(A)->Q_z enc(A)).','Transport':'Prf_N(T_f(A,x,y),E(y,x)->(enc(A)->enc(S(A,x,y)))) and corresponding reverse conditional proof.','Alpha':'y not in FV(A)-{x} implies closed native proofs of Q_x enc(A) <-> Q_y enc(S(A,x,y)).','native_calculus':'Exact Q218 heads/rules and guarded numeric constructors, through the pinned native97 parent. No new inference.'},'recursion_obligation':'Audit constant call fanout and rank2*height+phase; prove substitution preserves height and supports. Convert recursion to an explicit fuelled stack/history with a primitive-recursive sufficient bound. The inequality alone is not the PRA correctness theorem.','refutation_direction':'Prf_Q(p,False) -> Prf_N218(Tr(p),1) gives Con(N218) -> Con(Q), not the opposite implication.','boundaries':['Uniform fixed-template instantiation/expansion and exact native numeric interpretation','All-input structural generator totality/correctness, including same-binder and capture branches','Deterministic functional-Q graph expansion, term value totality/uniqueness and functional substitution UI','Exact fixed interpreted arithmetic/equality/domain-nonemptiness suppliers and complete U/C1/C3/X0/theory bridges','Source-proof invariant G_V -> tau(A), final guard discharge, source encoding agreement','Native proof to command/trace and exact literal binary machine enumeration/simulation completeness'], 'non_PR_or_partial_risks':['Timeouts, node caps, recursion limits and assertion exits make current scripts partial on unrestricted inputs.','Dynamic Python exec/import and hashes are engineering mechanisms, not arithmetic theorem premises.','Fresh-name max and finite table scans are bounded primitive-recursive candidates once their coding and bounds are proved; they are not unbounded search.','Do not implement translation by searching for a native proof or running the machine until it halts.','External model selection, arbitrary truth/satisfaction or Henkin-diagram oracles are not the proposed explicit primitive-recursive translator.','Fixed-input certificate checking and per-input replay do not establish a uniform schema-instance generator.'], 'PRA_vs_weak_base':'PRA route requires primitive-recursive totality and correctness, without a polynomial-size claim. Existing cut-local Q+I-Delta0+Omega1 bounds impose additional size/packing/absoluteness obligations and are not discharged by PRA uniformization.','optional_methods':{'finite_fragments':'Extract the finite axiom list used by an input refutation and compile proofs of its relativized instances plus a nonempty structure. No external satisfaction predicate or compactness oracle. Ordinary Q has fixed arithmetic axioms; logical/UI schemas still need uniform handling.','WKL0':'Only an alternative after a valid WKL0 proof of the exact Pi02 proof-existence assertion and applicable conservativity. It does not itself provide the explicit selected translator or its source/machine correctness.'},'native_replays':0,'proof_generation':False,'kernel_builds':0,'seconds':time.monotonic()-START}
assert report['seconds']<15
blob=(json.dumps(report,indent=2)+'\n').encode();assert len(blob)<200000
with(OUT/'source-review.json').open('xb')as f:f.write(blob)
print(json.dumps({'report_sha256':hashlib.sha256(blob).hexdigest(),'reviewer_sha256':report['reviewer_sha256'],'pdf':pdf,'seconds':report['seconds'],'inputs':len(inputs),'bytes':len(blob)},indent=2))
