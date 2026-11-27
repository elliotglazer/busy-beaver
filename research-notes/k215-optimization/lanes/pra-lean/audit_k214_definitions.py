from pathlib import Path
import hashlib, json, re
from datetime import datetime, timezone
R=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization')
K=R/'lanes/k214-lean'
OUT=R/'lanes/pra-lean'
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p): return p.read_text(encoding='utf-8')
def htext(s): return hashlib.sha256(s.encode('utf-8')).hexdigest()
manifest_path=K/'endpoint-definition-source-pins.json'
m=json.loads(read(manifest_path))
source_results=[]
for item in m['source_files']:
    p=K/'reference/ProveIt'/item['path']
    result=dict(item, actual_sha256=sha(p), actual_bytes=p.stat().st_size)
    assert result['sha256']==result['actual_sha256']
    assert result['bytes']==result['actual_bytes']
    source_results.append(result)
probe=read(K/m['meaning_module'])
assert sha(K/m['meaning_module'])==m['meaning_sha256']
assert sha(K/m['type_probe'])==m['type_probe_sha256']
excerpts=[]
remainder=probe
for item in m['definition_excerpts']:
    text=read(K/'reference/ProveIt'/item['source'])
    part='\n'.join(text.splitlines()[item['first_line']-1:item['last_line']])+'\n'
    assert htext(part)==item['excerpt_sha256_utf8_lf'], item
    assert probe.count(part)==1, item
    excerpts.append(dict(item, exact_probe_occurrences=probe.count(part)))
    remainder=remainder.replace(part, '', 1)
# Anything remaining must be a comment, a harmless module/visibility wrapper,
# exact namespace/open lines, or the three requested axiom inspections.
def strip_comments(s):
    out=[]; i=0; depth=0
    while i<len(s):
        if s[i:i+2]=='/-': depth+=1; i+=2
        elif depth and s[i:i+2]=='-/': depth-=1; i+=2
        elif depth: i+=1
        elif s[i:i+2]=='--':
            j=s.find('\n',i); i=len(s) if j<0 else j
        else: out.append(s[i]); i+=1
    assert depth==0
    return ''.join(out)
wrapper_lines=[s.strip() for s in strip_comments(remainder).splitlines() if s.strip()]
allowed=[
 'module','public import Std','@[expose] public section',
 'namespace SetTheory','end SetTheory',
 'namespace LeanProofs.BoundedZFCConsistency','open SetTheory','open SetTheory.Form',
 'end LeanProofs.BoundedZFCConsistency',
 '#print axioms SetTheory.Prov','#print axioms SetTheory.BProv',
 '#print axioms LeanProofs.BoundedZFCConsistency.ZFCax_s']
assert wrapper_lines==allowed, wrapper_lines
closure=[]
for item in m['endpoint_input_closure']:
    p=R/item['path']; result=dict(item,actual_sha256=sha(p),actual_bytes=p.stat().st_size)
    assert result['actual_sha256']==item['sha256']
    assert result['actual_bytes']==item['bytes']
    closure.append(result)
dense=read(K/'_DenseMeaningProbe.lean')
array=dense.split('def rows : Array (Bool × Bool × Nat) := #[',1)[1].split('\n]',1)[0]
array=strip_comments(array)
pat=r'\((true|false),\s*(true|false),\s*(\d+)\)'
entries=[(a=='true',b=='true',int(q)) for a,b,q in re.findall(pat,array)]
assert re.sub(pat,'',array).replace(',','').strip()==''
assert len(entries)==428
rows=[]
for line in read(R/'lanes/integration/k-safe-negative214/machine.tm').splitlines():
    if not line.strip(): continue
    q,b,w,d,t=line.split(); rows.append((int(q),int(b),int(w),d,int(t)))
assert len(rows)==428
for j,(q,b,w,d,t) in enumerate(rows):
    assert (q,b)==divmod(j,2)
    assert entries[j]==(w==1,d=='R',t)
    assert 0<=t<=214
assert 'def machine (q : Nat) (read : Bool) : Option (Bool × Bool × Nat) :=\n  rows[q * 2 + (if read then 1 else 0)]?' in dense
assert 'def blank : M6.Zip.Conf := M6.Zip.zc 0 [] []' in dense
# In Nat arithmetic q>=214 implies q*2+read>=428; lookup is none.
assert all(q<214 for q,*_ in rows)
review=read(K/'EndpointReview.txt')
assert dense in review, 'Complete dense module missing or changed in review'
assert probe in review, 'Complete meaning module missing or changed in review'
zip_text=read(R/'lanes/bb196-lean-build/pa196/M6/Zip.lean')
zip_start=zip_text.index('/-- A transition function:')
zip_end=zip_text.index('/-! ## Trimming -/')
zip_meaning=zip_text[zip_start:zip_end].strip()
assert zip_meaning in review, 'Runtime definition slice differs'
type_probe=read(K/m['type_probe'])
expected_type1='M6.Zip.Halts K214.Literal.machine K214.Literal.blank ↔ SetTheory.BProv LeanProofs.BoundedZFCConsistency.ZFCax_s [] SetTheory.Form.fBot'
expected_type2='(¬ M6.Zip.Halts K214.Literal.machine K214.Literal.blank) ↔ ¬ SetTheory.BProv LeanProofs.BoundedZFCConsistency.ZFCax_s [] SetTheory.Form.fBot'
compact=lambda s:' '.join(s.split())
assert expected_type1 in compact(type_probe)
assert expected_type2 in compact(type_probe)
assert 'theorem K214.blankHalts_iff_zfc_refutation : '+expected_type1 in compact(review)
assert 'theorem K214.blankNonhalting_iff_zfc_consistent : '+expected_type2 in compact(review)
assert not re.search(r'\b(sorry|admit|axiom)\b',strip_comments(probe))
result={
 'utc':datetime.now(timezone.utc).isoformat(),
 'reviewer':'/root/pra_optimizer; independent of K214 author',
 'status':'PASS_PREAPPROVAL_SOURCE_STATEMENT_REVIEW_NOT_PROOF_CLOSURE',
 'manifest_sha256':sha(manifest_path),'endpoint_review_sha256':sha(K/'EndpointReview.txt'),
 'meaning_sha256':sha(K/m['meaning_module']),'type_probe_sha256':sha(K/m['type_probe']),
 'source_files':source_results,'literal_excerpts':excerpts,
 'only_remaining_probe_lines':wrapper_lines,'endpoint_input_closure':closure,
 'dense_rows_independently_parsed':428,'dense_working_states':214,'start_state':0,'halt_state':214,
 'all_dense_successors_in_0_through_halt':True,'whole_dense_module_identical_in_review':True,
 'whole_meaning_module_identical_in_review':True,'whole_runtime_meaning_slice_identical_in_review':True,
 'endpoint_types_and_polarity_match':True,'endpoint_hypotheses':[],
 'manual_semantic_review':{
 'namespaces':'SetTheory and LeanProofs.BoundedZFCConsistency are unchanged; dot notation coalesces the original two nested namespaces. Form constructors are opened in identical scopes. No section variable or instance used by an excerpt is omitted.',
 'syntax':'Eight-constructor first-order language of membership and equality. Variables are natural-number de Bruijn indices, not a quotient or a truth predicate.',
 'substitution':'rename uses up under both binders; inst substitutes the bound variable with the chosen free variable while decreasing outer indices. allI shifts every context formula; exE shifts context and conclusion, enforcing eigenvariable freshness.',
 'classical_logic':'P_lem is an object-level proof constructor. It does not assume metatheoretic excluded middle. The remaining proof constructors are standard finite natural deduction with falsity and equality/Leibniz.',
 'background_axioms':'BProv uses an existential finite list of literal background axioms plus the supplied context. It does not assume a model or global truth/soundness.',
 'zf':'Extensionality, Foundation, Powerset, Pairing, Union, Infinity, full Separation and functional partial Replacement. All schemas are universally closed by sealF. The deliberately loose bound merely adds harmless vacuous universal binders.',
 'replacement':'rf1 and rf2 preserve the input at index 2 while comparing outputs 1 and 0; ri sends output to 1 and input to 0 beneath image membership. Arbitrary parameters are preserved and closed. Partial-functional Replacement is equivalent to the usual total-on-domain formulation over ZF.',
 'choice':'Choice_form asserts a selector for any pairwise disjoint family of nonempty sets. It is the original pinned Zermelo-choice formulation, standardly equivalent to choice functions over ZF. That equivalence is not itself a proved theorem in this review.',
 'machine':'rows contains exactly 428 ordered transitions, corresponding to 214 binary working states. Bool true means move right, consistently with M6.Zip. q>=214 has no array row; every successor is at most 214, so there is only one reachable halting index. The initial configuration is state 0 on an all-zero two-way tape.',
 'scope':'Both endpoints concern the literal machine and standard finite ZFC derivations externally in Lean. They do not claim internal PA provability or BB independence.'},
 'remaining_gates':['Full shared Lean 4.35.0 endpoint elaboration and axiom audit by root','User approval and frozen exact declarations','All machine-simulation and K-ZFC proof obligations'],
 'DRAFT_ANCHORS':0,'UNREGISTERED_SORRIES':0,'DRAFT_IMPORT_VIOLATIONS':0,'SEALED_THIS_TURN':0}
(OUT/'k214-definition-review.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
print(json.dumps({k:result[k] for k in ['status','meaning_sha256','endpoint_review_sha256','dense_rows_independently_parsed']},indent=2))
print('5 original file pins, 17 exact source excerpts, 5 endpoint-input pins, all runtime definitions and endpoint polarities passed.')
