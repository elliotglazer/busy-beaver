from pathlib import Path
import re,json,hashlib,time
ROOT=Path(__file__).resolve()
while not (ROOT/'AGENTS.md').exists(): ROOT=ROOT.parent
OUT=Path(__file__).resolve().parent
BASE=ROOT/'lanes/efa-lean/source-completion-20261119/formula-syntax/formula-equivalence/substitution/renderer-choice'
START=time.perf_counter()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def strip(t):
    out=[];i=0;depth=0;string=False
    while i<len(t):
        if depth:
            if t.startswith('/-',i):depth+=1;out.extend('  ');i+=2
            elif t.startswith('-/',i):depth-=1;out.extend('  ');i+=2
            else:out.append('\n' if t[i]=='\n' else ' ');i+=1
        elif string:
            if t[i]=='\\':out.extend('  ');i+=2
            elif t[i]=='"':string=False;out.append(' ');i+=1
            else:out.append('\n' if t[i]=='\n' else ' ');i+=1
        elif t.startswith('/-',i):depth=1;out.extend('  ');i+=2
        elif t.startswith('--',i):
            j=t.find('\n',i);j=len(t) if j<0 else j;out.extend(' '*(j-i));i=j
        elif t[i]=='"':string=True;out.append(' ');i+=1
        else:out.append(t[i]);i+=1
    assert depth==0 and not string
    return ''.join(out)
assert sha(BASE/'handoff.json')=='7c40f721fff88f260ab253352edf0900e31201cbc982ed38cac7a8278c4d33bc'
hand=json.loads((BASE/'handoff.json').read_text())
for name,want in hand['files'].items():assert sha(BASE/name)==want,name
pins=json.loads((BASE/'input-pins.json').read_text())
for rel,want in pins.items():assert sha(ROOT/rel)==want,rel
closure=json.loads((OUT/'independent-source-closure-v2.json').read_text())
for row in closure['modules'].values():assert sha(ROOT/row['path'])==row['sha256']
for rel,row in closure['pinned_interfaces'].items():assert sha(ROOT/rel)==row['sha256']
texts={name:strip((BASE/name).read_text(encoding='utf-8')) for name in ['RendererAlphaPreparation.lean','RendererAmbientTerms.lean','RendererAmbientFormulas.lean','FaithfulRendererChoice.lean']}
def validate(t):
    for s in t.values():
        assert '@[expose] public section' in s
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|opaque|noncomputable)\b|#eval|run_cmd|native_decide',s)
        assert not re.search(r'Function\.Injective|EncodedImage|\.Targets\.',s)
    alpha=t['RendererAlphaPreparation.lean'];amb=t['RendererAmbientFormulas.lean'];faith=t['FaithfulRendererChoice.lean'];terms=t['RendererAmbientTerms.lean']
    assert '⟨negateImplication p.2, negateImplication p.1⟩' in alpha
    assert 'impCongr a a\' b b\' p.2 q.1' in alpha
    assert 'rendererNeg (rendererAll label (rendererNeg p))' in alpha
    assert 'different allNamesFresh result.property' in alpha
    assert 'allNamesFresh result.property' in alpha
    assert 'free ((EFA1.Proof.NormalizationFreeVars.mem_freeVars_normalize_iff' in alpha
    assert '(free : ¬ t.FVar? x)' in terms
    assert '(free : ¬ φ.FVar? x)' in amb
    assert 'revert free\n  revert names x y reserve\n  induction φ using Semiformula.rec\'' in amb
    assert len(re.findall(r'^  \| h',amb,re.M))==8
    assert amb.count('let z := freshName (x :: y :: oldA :: oldB :: (freeVars A ++ freeVars B))')==2
    assert amb.count('have leftBody := ih (oldA :> names) oldA z [] (binderName_not_free names body)')==2
    assert amb.count('have rightBody := ih (oldB :> targetNames) oldB z []')==2
    assert amb.count('have renamedBody := ih (z :> names) x y [] bodyFree')==2
    assert amb.count('renameLabels_cons_of_ne names z x y avoided.1')==2
    assert amb.count('(rendererSymm rightChoice)')==2
    assert 'faithfulRendererChoice' not in amb
    assert amb.count('readFormula_renameAmbient')==1
    assert faith.count('by_cases same : a = b')==2
    assert faith.count('readFormula_renameAmbient (a :> names) body a b [] aFree')==2
    assert faith.count('renameLabels_head names a b aBound')==2
    assert 'freshName (x :: (termVars u ++ (Matrix.toList names ++ (body.fvarList ++ reserve))))' in faith
    assert 'let sourceReserve := (Semiformula.all body).fvarList ++ Matrix.toList names' in faith
    assert 'let sourceReserve := (Semiformula.exs body).fvarList ++ Matrix.toList names' in faith
    assert faith.count('choice.1 x u sourceReserve reserve')==2
    assert faith.count('choice.2 x u reserve sourceReserve')==2
    assert faith.count('reserve [] fresh.1 fresh.2.1')==2
    assert faith.count('normalSubstResult_eq_prepared] using h')==2
validate(texts)
controls=[]
def corrupt(name,file,old,new):
    assert old in texts[file],name
    d=dict(texts);d[file]=d[file].replace(old,new,1)
    try:validate(d)
    except AssertionError:controls.append(name);return
    raise AssertionError('control survived: '+name)
A='RendererAlphaPreparation.lean';M='RendererAmbientFormulas.lean';F='FaithfulRendererChoice.lean';T='RendererAmbientTerms.lean'
corrupt('negation polarity',A,'⟨negateImplication p.2, negateImplication p.1⟩','⟨negateImplication p.1, negateImplication p.2⟩')
corrupt('implication antecedent direction',A,"impCongr a a' b b' p.2 q.1","impCongr a a' b b' p.1 q.1")
corrupt('reverse alpha success consumption',A,'different allNamesFresh result.property','different allNamesFresh unrelated')
corrupt('term actual free-name condition',T,'(free : ¬ t.FVar? x)','(free : True)')
corrupt('formula actual free-name condition',M,'(free : ¬ φ.FVar? x)','(free : True)')
corrupt('generalized induction motive',M,'revert names x y reserve','revert names x y')
corrupt('freshness reserve omits oldB',M,'x :: y :: oldA :: oldB ::','x :: y :: oldA ::')
corrupt('right smaller-body call omitted',M,'have rightBody := ih (oldB :> targetNames) oldB z []','have rightBody := invented')
corrupt('third smaller-body call changes direction',M,'ih (z :> names) x y [] bodyFree','ih (z :> names) y x [] bodyFree')
corrupt('circular renderer premise',M,'def readFormula_renameAmbient','def faithfulRendererChoiceAssumed')
corrupt('equal-label branch removed',F,'by_cases same : a = b','by_cases same : a ≠ b')
corrupt('retained label freshness removed',F,'renameLabels_head names a b aBound','renameLabels_head names a b hidden')
corrupt('common label omits body support',F,'body.fvarList ++ reserve','reserve')
corrupt('old prepared reserve changed',F,'let sourceReserve := (Semiformula.all body).fvarList ++ Matrix.toList names','let sourceReserve := []')
corrupt('old prepared output identification omitted',F,'normalSubstResult_eq_prepared] using h','unrelated] using h')
corrupt('exposure removed',F,'@[expose] public section','public section')
corrupt('injective carrier added',M,'(names : Fin n → Nat)','(names : Fin n → Nat) (injective : Function.Injective names)')
for row in closure['modules'].values():
    s=strip((ROOT/row['path']).read_text(encoding='utf-8'))
    assert not re.search(r'\b(sorry|admit|unsafe)\b',s),row['path']
    assert not re.search(r'(?m)^\s*(?:(?:public|private|protected)\s+)?axiom\b',s),row['path']
    assert not re.search(r'^\s*(?:public )?import .*\.Targets\.',s,re.M)
b=json.loads((OUT/'binder-review-v2.json').read_text(encoding='utf-8'))
assert len(b['declarations'])==27 and len(b['rows'])==154
assert b['roles']=={'data':103,'proof':35,'typing':16}
assert all(r['classification'] in ['SOURCE','TYPING'] for r in b['rows'])
assert b['instance_binders']==0 and b['expanded_logical_leaves']==45
for p in OUT.iterdir():
    if p.is_file(): assert p.stat().st_size<3*1024*1024
receipt={'status':'PASS independent static identity, source-consumption anchors and corruption controls only','producer_handoff_sha256':sha(BASE/'handoff.json'),'producer_pin_count':len(pins),'independent_modules':len(closure['modules']),'independent_edges':sum(map(len,closure['edges'].values())),'independent_interface_pins':len(closure['pinned_interfaces']),'declarations':27,'header_binders':154,'roles':b['roles'],'expanded_derivation_and_freshness_inputs':45,'nested_local_typing_binders':8,'EXCESS':0,'controls':controls,'checker_revision':'v1 rejected the existing frozen Calculus.Derivation constructor named axiom; v2 scans actual axiom commands separately and preserves that constructor unchanged.','elapsed_seconds':time.perf_counter()-START,'builds':0,'source_proof_execution':0,'machine_runs':0,'proof_replay':0,'remote_observation':0,'scope':'A text/pin check supports the separate conventional source review; no Lean elaboration, kernel or endpoint promotion.'}
(OUT/'independent-static-receipt-v2.json').write_text(json.dumps(receipt,indent=2),encoding='utf-8')
print(json.dumps(receipt,indent=2))
