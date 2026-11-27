"""Independent bounded source diagnostics. Never imports/runs Lean or producer code.
Only writes receipts in this checker directory; in-memory mutations are static controls.
This is not a parser/elaborator or a mathematical proof checker.
"""
from pathlib import Path
import json, hashlib, re, time
from collections import Counter
START=time.perf_counter()
OUT=Path(__file__).resolve().parent
ROOT=OUT.parents[2]
assert OUT.name == 'efa-free-rewrite-independent-review-20261119'
PACKET=ROOT/'lanes/efa-lean/source-completion-20261119/formula-syntax/formula-equivalence/substitution/renderer-choice/free-rewrite'
BASE=ROOT/'lanes/efa-lean/source-completion-20261119'
PROJECT=ROOT/'lanes/champion-lean-build/project'
NEW=['FoundationFreeRewriteOperations','FoundationFreeRewriteComparison','FoundationFreeRewriteConsumers']
EXPECTED_SHA=['2444f04a732eb68361ded5434174fbaab8b2506c0fdea24315b96b0894f0e75a','5cd92adc12f172310c387202a3cfbaf565384c5947be901a107c5eb1ad2ebc49','fc5ec2c8ef167e97b8c6711ad1213758c5392aced7cebacbec978c02074e6259']
EXPECTED_NAMES=[['freeRewrite','q_freeRewrite','formula_freeRewrite_all','formula_freeRewrite_exists','normalSubstResult_falsum_term','normalSubst_readAtom_freeRewrite'],['normalSubst_readFormula_freeRewrite'],['preparedSubstitution_freeRewrite','preparedSubstitution_freeRewrite_empty','freeRewriteReadback_of_prepared','prepared_of_freeRewriteReadback','instantiateReadback_freeRewrite','specializeReadback_freeRewrite']]
EXPECTED_BINDERS=[['n x u','n x u','n x u body','n x u body','x u reserve','n k names x u r ts reserve boundFresh'],['n names φ x u reserve boundFresh'],['n names φ x u boundFresh','φ x u','n names φ x u boundFresh p','n names φ x u boundFresh p','n names φ x u reserve boundFresh','n names φ x u reserve boundFresh p']]
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p): return p.read_text(encoding='utf-8-sig')
def load(p): return json.loads(read(p))
def save(name,v):
    p=OUT/name; p.write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    assert p.stat().st_size < 3*1024*1024 and len(read(p).split()) < 50000

def strip(s):
    # Retain offsets/newlines while masking nested Lean comments and strings.
    a=list(s); i=0; level=0; string=False
    while i<len(s):
        if level:
            if s.startswith('/-',i): a[i:i+2]='  ';level+=1;i+=2;continue
            if s.startswith('-/',i): a[i:i+2]='  ';level-=1;i+=2;continue
            if s[i]!='\n': a[i]=' '
            i+=1;continue
        if string:
            if s[i]=='\\':
                a[i]=' ';i+=1
                if i<len(s): a[i]=' ';i+=1
                continue
            if s[i]=='"': string=False
            if s[i]!='\n': a[i]=' '
            i+=1;continue
        if s.startswith('/-',i): a[i:i+2]='  ';level=1;i+=2;continue
        if s.startswith('--',i):
            while i<len(s) and s[i]!='\n': a[i]=' ';i+=1
            continue
        if s[i]=='"': a[i]=' ';string=True
        i+=1
    assert not level and not string
    return ''.join(a)

def decls(s):
    clean=strip(s); ans=[]
    matches=list(re.finditer(r'(?m)^(def|theorem)\s+(\w+)',clean))
    for pos,m in enumerate(matches):
        stop=matches[pos+1].start() if pos+1<len(matches) else len(clean)
        i=m.end(); binders=[]
        while True:
            while clean[i].isspace(): i+=1
            if clean[i] not in '({[': break
            opening=clean[i]; j=i+1; stack=[{'(' : ')','{':'}','[':']'}[opening]]
            while stack:
                c=clean[j]
                if c in '({[': stack.append({'(' : ')','{':'}','[':']'}[c])
                elif c in ')}]': assert c==stack.pop()
                j+=1
            inside=clean[i+1:j-1]; names,typ=inside.split(':',1)
            for name in names.split(): binders.append({'name':name,'type':' '.join(typ.split()),'implicit':opening=='{'})
            i=j
        assert clean[i]==':'
        sep=clean.index(':=',i,stop)
        ans.append({'name':m[2],'kind':m[1],'line':clean[:m.start()].count('\n')+1,'binders':binders,'result_type':' '.join(clean[i+1:sep].split()),'signature':clean[m.start():sep].strip(),'body':clean[sep+2:stop].strip()})
    return ans

raw={name:read(PACKET/(name+'.lean')) for name in NEW}
parsed={name:decls(raw[name]) for name in NEW}
anchor_manifest=load(ROOT/'targets/champions-manifest.json')
forbidden={a['module'] for a in anchor_manifest['anchors']}|{a['provider_module'] for a in anchor_manifest['anchors']}

def guards(texts):
    ds={name:decls(texts[name]) for name in NEW}
    for mod,names,binders in zip(NEW,EXPECTED_NAMES,EXPECTED_BINDERS):
        assert [d['name'] for d in ds[mod]]==names, 'declarations'
        assert [' '.join(b['name'] for b in d['binders']) for d in ds[mod]]==binders, 'exact inputs'
        for d in ds[mod]:
            for b in d['binders']:
                if b['name']=='boundFresh': assert b['type']=='∀ i, names i ≠ x', 'ambient condition'
    clean='\n'.join(strip(texts[m]) for m in NEW)
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|opaque|noncomputable|native_decide)\b|#eval|#reduce',clean), 'forbidden token'
    for mod in forbidden: assert mod not in clean, 'quarantined module'
    op,comp,cons=[strip(texts[m]) for m in NEW]
    assert 'Rew.rewrite (fun y => if y = x then u else Semiterm.fvar y)' in op
    assert '(freeRewrite x u).q = freeRewrite x (Rew.bShift u)' in op
    assert 'Rew.q_rewrite' in op and 'Rew.bShift_fvar' in op
    assert 'readAtom_rewrite_subst names x u r ts boundFresh' in op
    cases=re.findall(r'^  \| (\w+)',comp,re.M)
    assert cases==['hverum','hfalsum','hrel','hnrel','hand','hor','hall','hexs'], 'all eight constructors'
    assert 'revert names x u reserve' in comp
    for branch in ['hall','hexs']:
        body=comp.split('  | '+branch+' ',1)[1].split('\n  | ',1)[0]
        for token in ['rewritten.fvarList ++ reserve','commonRendererLabel_fresh','Semiformula.mem_fvarList_iff_fvar?.mpr occurs','ih (z :> names) x (Rew.bShift u) [] liftedFresh','simp only [readTerm_bShift] at bodyComparison','rendererSymm (preparedSubstitution_change_reserve','rendererSymm targetToCommon']:
            assert token in body, branch+': '+token
        if branch=='hall':
            for token in ['prepared_all_common','readFormula_all_with_label','rendererAll z bodyComparison','formula_freeRewrite_all']: assert token in body
        else:
            for token in ['prepared_exists_common','readFormula_exists_with_label','rendererExists z bodyComparison','formula_freeRewrite_exists']: assert token in body
    c={d['name']:d for d in ds[NEW[2]]}
    p=c['preparedSubstitution_freeRewrite']
    assert p['result_type'].count('(preparedSubstitution names φ x (readTerm names u)).val') == 2
    assert 'Rew.rewrite (fun y => if y = x then u else Semiterm.fvar y)' in p['result_type']
    assert '(φ.fvarList ++ Matrix.toList names) boundFresh' in p['body']
    assert 'normalSubstResult_eq_prepared' in p['body']
    assert 'preparedSubstitution_freeRewrite Fin.elim0 φ x u (fun i => Fin.elim0 i)' in c['preparedSubstitution_freeRewrite_empty']['body']
    assert 'Derivation.mp p (preparedSubstitution_freeRewrite names φ x u boundFresh).1' in c['freeRewriteReadback_of_prepared']['body']
    assert 'Derivation.mp p (preparedSubstitution_freeRewrite names φ x u boundFresh).2' in c['prepared_of_freeRewriteReadback']['body']
    inst=c['instantiateReadback_freeRewrite']['body']
    assert 'allCongr x a normal.result normal.forward' in inst
    assert 'Derivation.instantiate x normal.result result.val replacement result.property' in inst
    assert '(normalSubst_readFormula_freeRewrite names φ x u reserve boundFresh).1' in inst
    assert 'Derivation.mp p (instantiateReadback_freeRewrite names φ x u reserve boundFresh)' in c['specializeReadback_freeRewrite']['body']
    return True
assert guards(raw)

controls=[]
def mutate(label,mod,old,new):
    assert old in raw[mod], label
    altered=dict(raw); altered[mod]=altered[mod].replace(old,new,1)
    try: guards(altered)
    except (AssertionError,ValueError,IndexError) as e:
        controls.append({'name':label,'kind':'in_memory_source_text_mutation','rejected':True,'reason':str(e) or type(e).__name__})
    else: raise AssertionError('Negative control escaped: '+label)
op,co,cu=NEW
mutate('missing_negative_relation_constructor',co,'| hnrel n k r ts =>','| hnrel_removed n k r ts =>')
mutate('q_unshifted_replacement',op,'(freeRewrite x u).q = freeRewrite x (Rew.bShift u)','(freeRewrite x u).q = freeRewrite x u')
mutate('unshifted_body_IH',co,'ih (z :> names) x (Rew.bShift u) [] liftedFresh','ih (z :> names) x u [] liftedFresh')
mutate('omit_transformed_support',co,'rewritten.fvarList ++ reserve','reserve')
mutate('strengthened_injective_names',co,'(boundFresh : ∀ i, names i ≠ x)','(injective : Function.Injective names) (boundFresh : ∀ i, names i ≠ x)')
mutate('strengthened_replacement_freshness',co,'(boundFresh : ∀ i, names i ≠ x)','(uFresh : ¬ u.FVar? x) (boundFresh : ∀ i, names i ≠ x)')
mutate('weakened_ambient_condition',co,'(boundFresh : ∀ i, names i ≠ x)','(boundFresh : True)')
mutate('different_prepared_output',cu,'(preparedSubstitution names φ x (readTerm names u)).val','(inventedPreparation names φ x (readTerm names u)).val')
# Both displayed occurrences must be changed to trigger the exact endpoint guard.
altered=dict(raw); altered[cu]=altered[cu].replace('(preparedSubstitution names φ x (readTerm names u)).val','(inventedPreparation names φ x (readTerm names u)).val')
try: guards(altered)
except AssertionError: controls.append({'name':'both_prepared_endpoints_replaced','kind':'in_memory_source_text_mutation','rejected':True})
else: raise AssertionError('prepared endpoint control escaped')
mutate('wrong_prior_reserve',cu,'(φ.fvarList ++ Matrix.toList names) boundFresh','[] boundFresh')
mutate('wrong_forward_MP_direction',cu,'boundFresh).1','boundFresh).2')
mutate('assumed_substitution_success',cu,'replacement result.property','replacement assumedSuccess')
mutate('existential_replaced_by_universal_helper',co,'prepared_exists_common','prepared_all_common')
mutate('omit_target_comparison_reversal',co,'rendererSymm targetToCommon','targetToCommon')
mutate('draft_target_import',op,'public import Champion.EFA303.Proof.FaithfulRendererChoice','public import Champion.EFA303.Targets.HaltsIffCalculus\npublic import Champion.EFA303.Proof.FaithfulRendererChoice')
mutate('admitted_proof',op,'by_cases same : y = x','sorry\n  by_cases same : y = x')

# Pin the exact reviewed packet, full prose proof, predecessors and frozen inputs.
pins=load(PACKET/'input-pins.json'); checked=[]
for rel,expected in pins.items():
    actual=sha(ROOT/rel); assert actual==expected, 'input pin '+rel
    checked.append({'path':rel,'sha256':actual,'bytes':(ROOT/rel).stat().st_size})
assert len(checked)==97
handoff=load(PACKET/'handoff.json')
for name,expected in handoff['files'].items(): assert sha(PACKET/name)==expected,name
for name,expected in zip(NEW,EXPECTED_SHA): assert sha(PACKET/(name+'.lean'))==expected,name
assert sha(PACKET/'source-proof-audit.txt')=='f808fc8cff463ee802202b4b04980a5a45f62f68d33107988194c5b033fced7a'
accepted=ROOT/'review/efa303-renderer-choice-source-accepted-20261119.json'
assert sha(accepted)=='66f1a544111d443b1bcca9ed793a73cf0fea711eab7ce65abe57e0605c159fa6'
frozen=load(accepted)['frozen_inputs']; assert len(frozen)==15
for entry in frozen: assert sha(ROOT/entry['path'])==entry['sha256'],entry['path']
assert len(anchor_manifest['anchors'])==8
for a in anchor_manifest['anchors']:
    assert a['state']=='DRAFT_SORRY' and a['proof_status']=='FROZEN_UNPROVED'
    assert sha(ROOT/a['path'])==a['full_file_sha256']
    assert len(re.findall(r'\bsorry\b',strip(read(ROOT/a['path']))))==1

# Reconstruct the intended staged overlay independently from the named source layers.
layers=[BASE,BASE/'bound-term-operations',BASE/'formula-syntax',BASE/'formula-syntax/formula-equivalence',PACKET.parent.parent,PACKET.parent,PACKET]
overlay={}
for layer in layers:
    for p in sorted(layer.glob('*.lean')):
        module='Champion.EFA303.Proof.'+p.stem
        assert module not in overlay, 'duplicate staged module '+module
        overlay[module]=p
closure={}; external=set(); todo=['Champion.EFA303.Proof.FoundationFreeRewriteConsumers']; holes=[]
while todo:
    module=todo.pop()
    if module in closure: continue
    assert module not in forbidden, 'draft import '+module
    path=overlay.get(module,PROJECT/(module.replace('.','/')+'.lean'))
    assert path.is_file(), 'missing module '+module
    source=strip(read(path))
    imports=re.findall(r'(?m)^\s*(?:public\s+)?import\s+([\w.]+)',source)
    found=re.findall(r'\b(?:sorry|admit)\b|(?m:^\s*(?:(?:private|protected|public)\s+)*axiom\s+)',source)
    assert not found, 'unregistered hole '+module
    closure[module]={'path':path.relative_to(ROOT).as_posix(),'sha256':sha(path),'imports':imports}
    for imp in imports:
        if imp.startswith('Champion.'): todo.append(imp)
        else: external.add(imp)
assert len(closure)==31
producer_closure=load(PACKET/'source-check.json')['champion_import_closure']
assert closure==producer_closure,'independent closure differs from claimed closure'

roles={'n':'Bound arity parameter; no mathematical assumption.','k':'Relation arity parameter; actual RelationSymbol k is unrestricted.','names':'Arbitrary label vector; may repeat and may collide with free labels other than x.','x':'Actual substituted free variable.','u':'Arbitrary exact-signature replacement term, allowing bound variables and free x.','body':'Arbitrary actual Foundation quantifier body, at arity n+1.','φ':'Arbitrary actual Foundation formula, not restricted to encoded syntax.','r':'Actual relation symbol; exact signature has equality and less-than.','ts':'Arbitrary actual tuple of terms of relation arity.','reserve':'Arbitrary finite reserved list; no premise about its contents.','boundFresh':'Uniform source condition preventing readback of retained bound variables from being changed by named substitution at x.','p':'Actual finite derivation consumed by minor-first MP; not a premise of the principal comparison.'}
rows=[]; descriptions=[]
for mod in NEW:
    for d in parsed[mod]:
        for b in d['binders']:
            row={'module':mod,'declaration':d['name'],'line':d['line'],**b,'classification':'TYPING' if b['implicit'] and b['type']=='Nat' else 'SOURCE','reason':roles[b['name']]}
            if b['name']=='boundFresh': row['expanded_bound_input']={'i':'arbitrary Fin n','conclusion':'names i ≠ x','consumer':'atom bvar case; quantifier liftedFresh successor case; propagated by principal consumers'}
            if b['name']=='p': row['consumer']='Derivation.mp p with computed comparison .1/.2 or instantiateReadback_freeRewrite, as shown in exact body'
            rows.append(row)
        descriptions.append({'module':mod,'name':d['name'],'kind':d['kind'],'line':d['line'],'exact_result_type':d['result_type'],'signature_sha256':hashlib.sha256(d['signature'].encode()).hexdigest(),'body_sha256_comment_string_masked':hashlib.sha256(d['body'].encode()).hexdigest(),'body_verdict':'CONVENTIONAL_SOURCE_MATCH_NOT_ELABORATED','principal_extra_assumptions':[]})
counts=dict(Counter(r['classification'] for r in rows))
assert len(rows)==71 and counts=={'TYPING':12,'SOURCE':59}
save('binder-review.json',{'status':'ALL_71_TOP_LEVEL_BINDERS_INDEPENDENTLY_CLASSIFIED','rows':rows,'counts':counts,'STANDING':0,'RULED':0,'EXCESS':0,'nested_binders':'Expanded boundFresh and proof-input roles here; all induction/lambda/internal computed binders reviewed in independent-review.txt.'})
save('declaration-review.json',{'declarations':descriptions,'semantic_definition':'freeRewrite is a literal abbreviation for actual Rew.rewrite; other defs produce finite proofs, not replacement semantic predicates.'})
save('source-identities.json',{'packet_handoff':{'path':(PACKET/'handoff.json').relative_to(ROOT).as_posix(),'sha256':sha(PACKET/'handoff.json')},'new_sources':[{'path':(PACKET/(n+'.lean')).relative_to(ROOT).as_posix(),'sha256':sha(PACKET/(n+'.lean'))} for n in NEW],'full_source_proof_sha256':sha(PACKET/'source-proof-audit.txt'),'input_pins_checked':checked,'frozen_15':frozen,'accepted_renderer_record_sha256':sha(accepted)})
save('import-closure.json',{'kind':'INTENDED_STAGED_SOURCE_OVERLAY_NOT_CURRENT_BUILT_ENVIRONMENT','champion_modules':closure,'external_frontier_not_recursively_elaborated':sorted(external),'overlay_resolution':'Independently discovered basename mapping in the seven named source directories; fallback to existing Champion project only.','forbidden_target_provider_modules':sorted(forbidden),'draft_import_violations':0,'unregistered_sorry_admit_axiom_text_hits':0})
elapsed=time.perf_counter()-START
assert elapsed<25
save('static-receipt.json',{'status':'PASS_STATIC_TEXT_DIAGNOSTICS_NOT_PROOF_CHECKING','elapsed_seconds':elapsed,'aggregate_diagnostic_runs_this_review':2,'earlier_attempt_wall_seconds':0.946,'aggregate_diagnostic_seconds_upper_bound':elapsed+0.946,'earlier_attempt':'Stopped on the frozen Calculus.Derivation constructor named axiom; corrected checker to distinguish constructor names from axiom declarations. No source change.','deadline_seconds':25,'new_declarations':13,'binders':71,'pin_count':97,'frozen_identities_unchanged':15,'prospective_champion_modules':31,'negative_controls':controls,'negative_control_count':len(controls),'negative_control_scope':'In-memory source text mutations checked by explicit structural/signature guards. They do not execute source algorithms or establish mathematical validity.','new_source_bytes':sum((PACKET/(n+'.lean')).stat().st_size for n in NEW),'new_source_whitespace_tokens':sum(len(raw[n].split()) for n in NEW),'DRAFT_ANCHORS':8,'EFA_DRAFT_ANCHORS':3,'BB196_SEALED_UNCHANGED':3,'SEALED_THIS_TURN':0,'builds':0,'proof_replays':0,'source_or_machine_execution':0,'remote_actions':0,'generated_proof_terms':0,'producer_checker_executed':False})
print(json.dumps({'status':'PASS','seconds':elapsed,'pins':len(checked),'closure_modules':len(closure),'binders':len(rows),'negative_controls':len(controls),'handoff_sha256':sha(PACKET/'handoff.json')}))