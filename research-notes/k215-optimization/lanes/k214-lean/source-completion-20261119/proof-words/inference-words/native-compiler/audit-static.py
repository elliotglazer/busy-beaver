"""Text/import/hash diagnostics only. Does not invoke Lean or execute proof/machine code."""
from pathlib import Path
import hashlib, json, re, time

START = time.perf_counter()
ROOT = Path.cwd().resolve()
REL = 'lanes/k214-lean/source-completion-20261119/proof-words/inference-words/native-compiler'
OWN = ROOT / REL
assert Path(__file__).resolve().parent == OWN
PRIOR = 'lanes/k214-lean/source-completion-20261119/proof-words/inference-words'
ADAPTER = 'lanes/integration/k214-native-calculus-implementation-20261119'

def read(rel):
    return (ROOT / rel).read_text(encoding='utf-8-sig')
def obj(rel):
    return json.loads(read(rel))
def digest(rel):
    data = (ROOT / rel).read_bytes()
    return {'path': rel, 'sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(data)}
def write(name, value):
    dest = OWN / name
    assert dest.resolve().parent == OWN
    dest.write_text(json.dumps(value, indent=2, ensure_ascii=False)+'\n', encoding='utf-8')

receipt_path = 'review/k214-inference-words-source-accepted-20261119.json'
receipt = obj(receipt_path)
old_map = obj(PRIOR+'/future-compilation-map.json')
old_check = obj(PRIOR+'/source-check.json')
adapter_check = obj(ADAPTER+'/static-check-v1.json')
expected = {}
def collect(value):
    if isinstance(value, dict):
        if isinstance(value.get('path'), str) and re.fullmatch('[0-9a-f]{64}', value.get('sha256','')):
            path = value['path'].replace('\\','/')
            prev = expected.get(path)
            assert prev is None or prev == value['sha256'], ('conflicting input pin',path)
            expected[path] = value['sha256']
        for child in value.values(): collect(child)
    elif isinstance(value, list):
        for child in value: collect(child)
for data in [receipt, old_map, old_check, adapter_check]: collect(data)
for path, sha in expected.items():
    assert digest(path)['sha256'] == sha, ('changed input',path)
frozen = receipt['frozen_inputs']
assert len(frozen) == 15

module_paths = {}
for item in old_map['orderedActualChampionClosure']:
    module_paths[item['module']] = item['path']
for module, item in adapter_check['local_import_closure'].items():
    module_paths[module] = item['path']
module_paths['K214NativeCalculus.Adapter'] = ADAPTER+'/K214NativeCalculus/Adapter.lean'
module_paths['K214NativeCalculus.SourceBinding'] = ADAPTER+'/K214NativeCalculus/SourceBinding.lean'
new_modules = ['Champion.K214.Source.NativeProofCompiler','Champion.K214.Source.NativeRefutationCandidate']
for name in new_modules:
    module_paths[name] = REL+'/'+name.replace('.','/')+'.lean'

def imports(source):
    return re.findall(r'(?m)^(?:public\s+)?import\s+([A-Za-z0-9_.]+)\s*$',source)
def resolve(module):
    if module in module_paths: return module_paths[module]
    roots = ['lanes/bb196-lean-build/pa196','lanes/champion-lean-build/project']
    for root in roots:
        candidate = root+'/'+module.replace('.','/')+'.lean'
        if (ROOT/candidate).is_file():
            module_paths[module] = candidate
            return candidate
    return None

closure, order, external = {}, [], set()
active = set()
forbidden_modules = {item['path'].split('/project/')[-1][:-5].replace('/','.')
    for item in frozen if '/project/' in item['path'] and not item['path'].endswith('/Meaning.lean')}
def visit(module):
    if module in closure: return
    assert module not in active, ('import cycle',module)
    path = resolve(module)
    if path is None:
        assert module in {'Std','Std.Tactic'}, ('unresolved local import',module)
        external.add(module)
        return
    assert module not in forbidden_modules, ('draft endpoint import',module)
    assert not any(x in module for x in ['.Targets.','.Providers.','DraftProvider']), ('quarantined import',module)
    active.add(module)
    source = read(path)
    deps = imports(source)
    for dep in deps: visit(dep)
    active.remove(module)
    record = dict(digest(path),module=module,imports=deps,destination=module.replace('.','/')+'.lean')
    closure[module] = record
    order.append(record)
for name in new_modules: visit(name)

sources = {name: read(module_paths[name]) for name in new_modules}
compiler, consumer = [sources[name] for name in new_modules]
for source in sources.values():
    assert source.lstrip().startswith('module\n')
    assert '@[expose] public section' in source and 'set_option autoImplicit false' in source
    assert not re.search(r'\b(sorry|admit|axiom|opaque|unsafe|partial|native_decide|run_tac)\b',source)
    assert not re.search(r'(?m)^(inductive|class|structure|abbrev|instance)\s',source)
checks = {
 'MP major first': '(nativeWord major ++ push) ++ (nativeWord minor ++ savedMP b)',
 'GEN preserves index': 'nativeWord premise ++ generalize i',
 'H1 literal selection': '| .h1 d h => select 6 d h 0',
 'H2 literal selection': '| .h2 d a h => select 5 d h a',
 'H3 literal selection': '| .h3 h d a => select 4 d h a',
 'H4 literal selection': '| .h4 h d a => select 3 d h a',
 'H5 literal selection': '| .h5 d h => select 2 d h 0',
 'H6 literal selection': '| .h6 d a h => select 1 d h a',
 'rho8 guard consumed': 'select_rho8 a b c u t w hu',
 'both gate guards consumed': 'select_guarded_gate a b c t w hca hcb',
 'literal gate producer': 'actualNativeGateValue a b c',
 'early MP halt retained': '⟨mpRemainder b,⟨a,pair (wim a b) w,0,0⟩,?_⟩',
 'caller continuation retained': '.halted (rest ++ tail) out',
 'actual reset stack retained': '.normal ⟨n,(resetStore s).w,0,0⟩',
 'nonempty encoded word': 'refutationWord p = .ax 0 0 0 :: (nativeWord p ++ [.shift])',
 'actual candidate source trace': 'candidate_halted_steps (refutationCandidate p tail) pointer s out h'
}
joined = compiler+'\n'+consumer
assert all(fragment in joined for fragment in checks.values())
negative_controls=[]
for name, fragment in checks.items():
    altered = joined.replace(fragment,'REMOVED_WIRING_FRAGMENT')
    assert fragment not in altered
    assert not all(f in altered for f in checks.values())
    negative_controls.append({'name':name,'mutation':'remove exact required source connection in memory','rejected':True})

# Record every header and each named binder without evaluating any Lean source.
declarations=[]
counts={}
for module, source in sources.items():
    for match in re.finditer(r'(?m)^(def|theorem)\s+([A-Za-z0-9_]+)\b',source):
        header = source[match.start():].split(':=',1)[0].strip()
        binders=[]
        for binder in re.finditer(r'[({]([^{}()]*?)\s*:\s*([^{}()]*?)[)}]',header):
            names,typ=binder.group(1).strip().split(),binder.group(2).strip()
            for name in names:
                if typ.startswith('NativeProof '): kind='SOURCE_PROOF_DATA'
                elif name=='hc': kind='LOCAL_COMPOSITION_SPECIFICATION'
                else: kind='SOURCE_DATA'
                binders.append({'name':name,'type':typ,'classification':kind})
                counts[kind]=counts.get(kind,0)+1
        if match.group(2)=='nativeWord':
            binders.append({'name':'anonymous proof argument','type':'NativeProof n','classification':'SOURCE_PROOF_DATA'})
            counts['SOURCE_PROOF_DATA']=counts.get('SOURCE_PROOF_DATA',0)+1
        declarations.append({'kind':match.group(1),'name':'K214.Source.ProofWords.'+match.group(2),
            'module':module,'path':module_paths[module],
            'line':source[:match.start()].count('\n')+1,'header':header,'binders':binders})
assert len(declarations)==16
assert sum(d['kind']=='theorem' for d in declarations)==11
assert counts.get('LOCAL_COMPOSITION_SPECIFICATION')==1
assert not any('Con(' in d['header'] or 'Prov ' in d['header'] or 'Halts' in d['header'] for d in declarations)

binding_report={
 'status':'MANUAL_SOURCE_CLASSIFICATION_PENDING_INDEPENDENT_REVIEW_AND_ELABORATION',
 'classes':{'SOURCE_DATA':'Numerals, stores, command words, and the numeric conclusion index.',
   'SOURCE_PROOF_DATA':'An actual finite NativeProof tree, the authorized compiler input. Its existence is not asserted.',
   'LOCAL_COMPOSITION_SPECIFICATION':'Observed executeWord halt for the generic append helper. All uses in final consumers are discharged internally.'},
 'counts':counts,'EXCESS_BINDERS':[],
 'arithmetic_conditions_inside_input_grammar':['r8 carries u <= a and select_rho8 consumes it','gate carries c != a and c != b and select_guarded_gate consumes both'],
 'fixed_boundary':'nativeWord uses clean caches in its displayed input store. resetNativeWord_result removes this input restriction with the actual reset stack.',
 'declarations':declarations}
write('binder-audit.json',binding_report)

base_pins=[digest(path) for path in sorted(expected)]
write('source-pins.json',{'status':'TEXT_HASHES_ONLY_NO_KERNEL_CLAIM','inputs':base_pins,
 'acceptanceReceipt':digest(receipt_path),'frozenInputsUnchanged':frozen,
 'nativeAdapterStatus':'PENDING_INDEPENDENT_REVIEW_UNCOMPILED',
 'adapterPins':[digest(ADAPTER+'/K214NativeCalculus/'+f+'.lean') for f in ['Adapter','SourceBinding']]})
write('future-compilation-map.json',{
 'status':'FUTURE_ONLY_NOT_EXECUTED','newModules':new_modules,'orderedLocalClosure':order,
 'externalToolchainBoundaries':sorted(external),
 'auditSource':digest(REL+'/NativeCompilerAudit.lean'),
 'newTheoremProbes':[d['name'] for d in declarations if d['kind']=='theorem'],
 'notImported':['Champion.K214.Source.FiniteSchedule','Champion.K214.Source.ResetRowWords','Champion.K214.Source.InferenceRowWords'],
 'procedure':['Await independent native-calculus and compiler source approval and separate build authorization.',
 'Stage only these pinned modules in dependency order in the existing shared Lean environment.',
 'Elaborate uncompiled predecessors and these new modules, then inspect the future probe types and transitive axioms.',
 'Do not change any frozen file, import a quarantined endpoint/provider, or promote a source node based on this source packet.'],
 'leanStatus':'UNCOMPILED_AXIOMS_UNOBSERVED','productionIntegration':False})

own_files=[p for p in OWN.rglob('*') if p.is_file() and p.name not in {'source-check.json','handoff.json'}]
size=sum(p.stat().st_size for p in own_files)
lexical_terms=sum(len(p.read_text(encoding='utf-8-sig').split()) for p in own_files)
assert size < 3*1024*1024 and lexical_terms < 50000
elapsed=time.perf_counter()-START
assert elapsed<25
result={'status':'STATIC_SOURCE_CONTROLS_PASS_NOT_ELABORATED',
 'elapsedSeconds':elapsed,'checkedInputPins':len(expected),'frozenPinsUnchanged':len(frozen),
 'localClosureModules':len(order),'externalToolchainBoundaries':sorted(external),
 'newDeclarations':len(declarations),'newTheorems':11,'newDefinitions':5,
 'binderCounts':counts,'EXCESS_BINDERS':[],
 'sourceWiringControls':list(checks),'negativeTextControls':negative_controls,
 'controlsLimit':'These controls reject textual wiring mutations; they do not execute proof trees or establish kernel correctness.',
 'artifactBytesBeforeReceipts':size,'lexicalTermsBeforeReceipts':lexical_terms,
 'frozenStatus':'8 DRAFT_SORRY/FROZEN_UNPROVED; 3 previously SEALED BB196; unchanged',
 'productionIntegration':False,'sourceNodePromotions':[],
 'leanInvocations':0,'lakeInvocations':0,'proofReplays':0,'sourceExecutions':0,'machineExecutions':0,'remoteActions':0,
 'serializedTraceTerms':0,'UNREGISTERED_SORRIES':0,'SEALED_THIS_TURN':[],
 'leanStatus':'UNCOMPILED_AXIOMS_UNOBSERVED','nativeAdapterStatus':'PENDING_INDEPENDENT_REVIEW'}
write('source-check.json',result)
files=[digest(str(p.relative_to(ROOT)).replace('\\','/')) for p in OWN.rglob('*') if p.is_file() and p.name!='handoff.json']
write('handoff.json',{
 'status':'BOUNDED_SOURCE_PACKET_COMPLETE_PENDING_REVIEW_AND_ELABORATION',
 'ownedDirectory':REL,'files':files,'newModules':new_modules,
 'completed':['Structural actual NativeProof compiler with all ten constructors',
 'Exact normal caller stack and caches; actual first-halt residual propagation',
 'Arbitrary incoming store reset with its exact real stack extension',
 'NativeProof 1 refutation word and explicit nonempty encoded candidate for every terminal residual',
 'Concrete positive Program.sites steps from candidate command entry'],
 'dependencies':{'nativeAdapter':'PENDING_INDEPENDENT_REVIEW_UNCOMPILED','rowAndInferenceWords':'SOURCE_ACCEPTED_UNCOMPILED'},
 'remaining':['Independent review and authorized elaboration/axiom inspection',
 'Outer scheduler and physical startup bridge; command soundness',
 'Frozen Prov/BProv calibration and intended-theory endpoint'],
 'new207StateConstruction':'No audit or equivalence to ZF207 is claimed. Reuse needs an independent calculus/decoder comparison.',
 'scopeDecision':'Packet finished and preserved. No further K214 proof expansion after root stop instruction.',
 'validation':result,'finalArtifactBytesExcludingHandoff':sum(x['bytes'] for x in files),
 'sourceNodePromotions':[],'SEALED_THIS_TURN':[]})
print(json.dumps({'status':result['status'],'seconds':elapsed,'inputs':len(expected),'closure':len(order),
 'declarations':len(declarations),'negativeTextControls':len(negative_controls),'bytesBeforeHandoff':sum(x['bytes'] for x in files)}))
