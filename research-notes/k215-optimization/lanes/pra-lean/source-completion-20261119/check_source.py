"""Small source-identity/hygiene check. It never invokes Lean or remote tools."""
from pathlib import Path
import hashlib
import json
import re
import time

ROOT = Path(__file__).resolve().parents[3]
OWNED = Path(__file__).resolve().parent
MODULE = OWNED / 'Champion/PRA243/Proof/ConstantOneConversion.lean'
AUDIT = OWNED / 'ConstantOneConversionAudit.lean'
PINS = {
    'targets/champions-manifest.json': '9cb6ce8dffcf673e0842b420b2fc26008c9722c945e9196e1cb5a2efeefc2bf7',
    'lanes/champion-lean-build/project/Champion/PRA243/Meaning.lean': '4a42a573f519c809de9b7aa8bdb347468ce1ea210786d155b5084101f7ca8fb2',
    'lanes/champion-lean-build/project/Champion/PRA243/Proof/RightIdentity.lean': 'ee75246c48b80e0497d57e0baecc332eb1f2b2e6e141009f9bd0a4592a0f056f',
    'lanes/champion-lean-build/first-lemmas2-results.json': 'f0a8b404e47351b23593cec81960811626f6e037b988adc58a28debbb52531be',
    'lanes/pra-machine/check_iter12_target_equivalence.py': '0ea2410aed38084410b981b2b01081f20a961b33bf267176cdd8cb8e6aa79c53',
    'lanes/pra-machine/pra_iter_horn12.py': 'a14d7a6b8323471922456745eb66d0373e1b155ce293a01955512bd83dda7279',
    'lanes/pra-lean/pra243-standard-consistency-comparison-source.txt': '1db026e5017cbdb8d555200887203e43c891b613f87af42ccf6783292ff6338a',
    'lanes/pra-lean/hilbert-lk-occurrence-adapter-source.txt': '2661906126251733ac55d14dfcd63a170c470e6942140a6980f202c30d2eaadc',
    'lanes/pra-lean/positive-tuple-instances-source.txt': '675f75eab601deacb1a828977f5e18d3a0493eccfcec25139c4e14f377351b96',
    'lanes/pra-lean/Proof/PositiveTupleInstances.lean': 'e68457b9bdf81f90c904836342151b477ce2c29f0dc94942956e0a49093077cd',
}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    start = time.perf_counter()
    for relative, expected in PINS.items():
        assert digest(ROOT / relative) == expected, relative
    manifest = json.loads((ROOT / 'targets/champions-manifest.json').read_text())
    for item in manifest['definitions']:
        assert digest(ROOT / item['path']) == item['sha256'], item['path']
    for item in manifest['anchors']:
        assert digest(ROOT / item['path']) == item['full_file_sha256'], item['path']
        assert item['state'] == 'DRAFT_SORRY'
        assert item['proof_status'] == 'FROZEN_UNPROVED'
    receipt = json.loads((ROOT / 'lanes/champion-lean-build/first-lemmas2-results.json').read_text())
    passed = next(x for x in receipt if x['name'] == 'Champion/PRA243/Proof/RightIdentity.lean')
    assert passed['pass'] and passed['sha256'] == PINS['lanes/champion-lean-build/project/Champion/PRA243/Proof/RightIdentity.lean']
    old_audit = next(x for x in receipt if x['name'] == 'FirstLemmasAudit.lean')
    assert old_audit['pass']
    assert "'PRA243.Proof.rightIdentity' does not depend on any axioms" in old_audit['log']
    module = MODULE.read_text(encoding='utf-8-sig')
    imports = re.findall(r'^(?:public )?import (.+)$', module, re.M)
    assert imports == ['Champion.PRA243.Meaning', 'Champion.PRA243.Proof.RightIdentity']
    for path in [MODULE, AUDIT]:
        text = re.sub(r'/\-.*?\-/', '', path.read_text(encoding='utf-8-sig'), flags=re.S)
        assert text.lstrip().startswith('module\n'), path.name
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by)\b', text), path.name
    public_defs = re.findall(r'^def (\w+)', module, re.M)
    assert public_defs == ['fromConstantOne', 'toConstantOne']
    assert 'PRA243.Proof.rightIdentity succ' in module
    assert 'eqTrans (Derivation.zero advance) h' in module
    assert '(eqSymm h)' in module
    assert all(a['provider_module'] not in imports and a['module'] not in imports for a in manifest['anchors'])
    artifacts = {str(p.relative_to(OWNED)).replace('\\', '/'): {
        'sha256': digest(p), 'bytes': p.stat().st_size
    } for p in [MODULE, AUDIT, OWNED / 'source-proof.txt', Path(__file__).resolve()]}
    total = sum(v['bytes'] for v in artifacts.values())
    assert total < 3 * 1024 * 1024
    seconds = time.perf_counter() - start
    assert seconds < 25
    print(json.dumps({
        'status': 'PASS_SOURCE_IDENTITY_AND_HYGIENE_ONLY',
        'seconds': seconds,
        'total_checked_artifact_bytes': total,
        'input_pins': PINS,
        'artifacts': artifacts,
        'frozen_definition_hashes_match': len(manifest['definitions']),
        'frozen_anchor_hashes_match': len(manifest['anchors']),
        'imports': imports,
        'public_definitions': public_defs,
        'rightIdentity_prior_receipt': 'EXACT_SOURCE_HASH_PASS_AND_RECORDED_EMPTY_AXIOMS',
        'new_lean_elaboration': 'NOT_RUN',
        'new_kernel_axiom_closure': 'NOT_RUN',
        'mathematical_proof_validation': 'DIRECT_SOURCE_REVIEW_ONLY',
        'source_reads_or_static_checks_do_not_certify_lean': True,
        'batch69_70': 'RESULTS_UNOBSERVED',
        'batch72': 'STAGED_UNSUBMITTED',
        'DRAFT_ANCHORS': [x['path'] for x in manifest['anchors']],
        'UNREGISTERED_SORRIES': {'count': 0, 'scope': 'owned new Lean files, textual check'},
        'DRAFT_IMPORT_VIOLATIONS': {'count': 0, 'scope': 'owned new Lean files, direct imports'},
        'SEALED_THIS_TURN': []
    }, indent=2))

if __name__ == '__main__':
    main()
