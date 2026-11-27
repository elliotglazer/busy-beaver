"""Small static source audit; no Lean, proof/certificate replay or producer execution."""
from pathlib import Path
import hashlib
import json
import re
import time

OWNED = Path(__file__).resolve().parent
TUPLES = OWNED.parent
ROOT = OWNED.parents[4]
PROJECT = ROOT / 'lanes/champion-lean-build/project'
PINS = {
 'targets/champions-manifest.json': '9cb6ce8dffcf673e0842b420b2fc26008c9722c945e9196e1cb5a2efeefc2bf7',
 'lanes/champion-lean-build/project/Champion/PRA243/Meaning.lean': '4a42a573f519c809de9b7aa8bdb347468ce1ea210786d155b5084101f7ca8fb2',
 'lanes/pra-lean/source-dependencies.json': 'e9a38ccbd02d30822aaf6fed71e0fa71fc6e72c9d0fb5e45e41fe3828580a7bd',
 'lanes/pra-machine/compiler-construction.txt': '94bc6e11301cb84cee5b3ca644079df53c8adc8b01a455f5837a43eae49639c2',
 'lanes/pra-machine/equation-calculus.txt': 'dfeba48be767cea3d90e643e445c73e27a61371c645e13c31d84caa51830187e',
 'lanes/pra-machine/pra12_compiler.py': 'fae3919cd5043bf2e86b8843677d5f10d264885407bd3e79ef31cde0d3c9f258',
 'lanes/pra-machine/pra12_equation_compiler.py': 'd2b62e9311dbc82a81b374ecbda512dd6e74c711307e4e44cb1ad8950ac8ef69',
 'lanes/pra-machine/pra12_calibration.py': 'bce923bb88de6d1fbbe6643601db2debc9904b23fe0316b1d4136134c74d686e',
 'lanes/pra-machine/pra12-recursion-calibration.json': '0fafbdbcdf35924628d2e4a257014aa25241e1749a3c8a5acc073c740cb69507',
 'lanes/pra-lean/source-completion-20261119/positive-instance/Champion/PRA243/Proof/EquationCompiler/HornEquality.lean': '69771b69a40e6cb4d94b1d00e7b266c95849d07eef4f3128e98a290aea6939f8',
 'lanes/pra-lean/source-completion-20261119/positive-instance/Champion/PRA243/Proof/EquationCompiler/PackedTuples.lean': '198428d0bd304803de07bbe5372ca15486c0dcf718e0c1db5904d367fb9d8ed2',
}
CODE_PINS = {
 'Champion/PRA243/Proof/EquationCompiler/FunctionCodes.lean': 'd4662d6ca70afc1c5f20930ccca90cd21c8c5a67d3775a057798f81d13d55eae',
 'Champion/PRA243/Proof/EquationCompiler/TermCompilation.lean': '915541a7eacf04b60a8366814def255ff909eb0e9810b66dfbf7c7a7b476cea8',
}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def uncomment(text):
    out, depth, i = [], 0, 0
    while i < len(text):
        if text[i:i+2] == '/-': depth += 1; i += 2
        elif depth and text[i:i+2] == '-/': depth -= 1; i += 2
        elif depth:
            if text[i] == '\n': out.append('\n')
            i += 1
        elif text[i:i+2] == '--':
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        else: out.append(text[i]); i += 1
    assert not depth
    return ''.join(out)

def main():
    start = time.perf_counter()
    for name, expected in PINS.items(): assert sha(ROOT / name) == expected, name
    for name, expected in CODE_PINS.items(): assert sha(OWNED / name) == expected, name
    manifest = json.loads((ROOT / 'targets/champions-manifest.json').read_text())
    for item in manifest['anchors']:
        assert sha(ROOT / item['path']) == item['full_file_sha256'], item['path']
        assert item['state'] == 'DRAFT_SORRY' and item['proof_status'] == 'FROZEN_UNPROVED'
    for item in manifest['definitions']:
        assert sha(ROOT / item['path']) == item['sha256'], item['path']
    forbidden = {a[k] for a in manifest['anchors'] for k in ['module', 'provider_module']}
    closure, external = {}, set()
    def visit(path):
        relative = path.relative_to(ROOT).as_posix()
        if relative in closure: return
        source = uncomment(path.read_text(encoding='utf-8-sig'))
        assert source.lstrip().startswith('module'), relative
        assert not re.search(r'\b(sorry|sorryAx|admit|unsafe|implemented_by)\b', source), relative
        assert not re.search(r'^\s*(?:public\s+)?axiom\s', source, re.M), relative
        imports = re.findall(r'^\s*(?:public\s+)?import\s+([\w.]+)', source, re.M)
        assert not forbidden.intersection(imports), relative
        closure[relative] = {'sha256': sha(path), 'imports': imports}
        for name in imports:
            if name.startswith('Champion.'):
                suffix = name.replace('.', '/') + '.lean'
                choices = [OWNED / suffix, TUPLES / suffix, PROJECT / suffix]
                selected = next((p for p in choices if p.exists()), None)
                assert selected is not None, name
                visit(selected)
            else: external.add(name)
    visit(OWNED / 'FunctionTermAudit.lean')
    source = '\n'.join(uncomment((OWNED / name).read_text()) for name in CODE_PINS)
    defs = re.findall(r'^def\s+(\w+)', source, re.M)
    assert defs == ['rawRecCode', 'functionCode', 'nullaryConstancy', 'nullaryComposition',
      'termCode', 'closedTermCode', 'termSubstitution', 'termCongruence', 'substituteEquation',
      'zeroInstance', 'projectionInstance', 'compositionInstance']
    assert not re.search(r'^\s*(?:theorem|inductive|structure)\s', source, re.M)
    assert all(word not in source for word in ['native_decide', 'norm_num', 'omega', '#eval', 'Derivation.iterUnique'])
    assert 'StandardPRA.Function' in source and 'StandardPRA.Term' in source
    assert 'nullaryConstancy (fs i) zero' in source
    assert 'termSubstitution (args i) sigma' in source
    assert 'composeFirstEq earlier' in source
    assert 'nullaryComposition m g fs' in source
    tokens = len(re.findall(r'\S+', source))
    assert tokens < 50000
    files = [OWNED / x for x in CODE_PINS] + [OWNED / 'FunctionTermAudit.lean',
       OWNED / 'source-proof.txt', Path(__file__).resolve()]
    artifacts = {p.relative_to(OWNED).as_posix(): {'sha256': sha(p), 'bytes': p.stat().st_size}
       for p in files}
    size = sum(a['bytes'] for a in artifacts.values())
    assert size < 3 * 1024 * 1024
    seconds = time.perf_counter() - start
    assert seconds < 25
    print(json.dumps({
      'status': 'ACTUAL_SYNTAX_COMPILER_COMPONENT_SOURCE_IMPLEMENTED_NOT_COMPILED',
      'seconds': seconds, 'input_pins': PINS, 'artifacts': artifacts,
      'checked_artifact_bytes': size, 'new_definition_count': len(defs),
      'exports': ['PRA243.EquationCompiler.' + d for d in defs],
      'new_source_lexical_tokens': tokens, 'expanded_certificate_terms': 0,
      'checked_champion_closure': closure,
      'external_imports_not_recursively_certified': sorted(external),
      'frozen_anchor_hashes_match': len(manifest['anchors']),
      'frozen_definition_hashes_match': len(manifest['definitions']),
      'prior_tuple_bytes_match': True,
      'implemented_scope': ['exact function and term codes', 'explicit closed-term dummy context',
        'actual nullary constancy and composition', 'full structural simultaneous substitution',
        'actual-syntax CONG and SUBST', 'actual-syntax zero, projection and composition DEF'],
      'recursion_equations': 'OPEN; exact real proof obligations recorded, never assumed',
      'full_equation_proof_interpreter': 'OPEN',
      'constant_one_refutation_input': 'NOT_SUPPLIED',
      'lean_elaboration': 'NOT_RUN', 'kernel_axiom_closure': 'NOT_RUN',
      'proof_or_certificate_replay': 'NOT_RUN', 'python_producer_execution': 'NOT_RUN',
      'raw_numeric_code_evaluation': 'NOT_RUN', 'remote_actions': 0,
      'batch69_70': 'RESULTS_UNOBSERVED', 'batch72': 'STAGED_UNSUBMITTED',
      'DRAFT_ANCHORS': [a['path'] for a in manifest['anchors']],
      'UNREGISTERED_SORRIES': {'count': 0, 'scope': 'checked source closure, textual only'},
      'DRAFT_IMPORT_VIOLATIONS': {'count': 0, 'scope': 'checked Champion source closure'},
      'SEALED_THIS_TURN': []
    }, indent=2))

if __name__ == '__main__': main()
