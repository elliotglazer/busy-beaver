"""Independent bounded hash/import audit; no Lean, remote calls or proof replay."""
from pathlib import Path
import hashlib
import json
import re
import time

OWNED = Path(__file__).resolve().parent
ROOT = OWNED.parents[3]
PROJECT = ROOT / 'lanes/champion-lean-build/project'
HELPER = 'lanes/efa-lean/source-completion-20261119/FoundationTermSubstitution.lean'
PINS = {
    HELPER: 'b6a0acf6776b6d4959168ca91e3691e45d102f36e57059141fb3a6db583ddede',
    'lanes/efa-lean/source-completion-20261119/source-proof-audit.txt': '7710a18730ca0b06288dace0511669fa83d22572d7a685c5c62004b2d325a463',
    'lanes/efa-lean/source-completion-20261119/input-pins.json': 'f469115bdc29612a1905d0f68688be32d6a7144a99462829c4a51f7401c22924',
    'lanes/efa-lean/source-completion-20261119/source-check.json': 'b25b3edce27a854ab3527be4e13adc6fa3ddc6b0b61cc84e80ed6c5eec474c42',
    'targets/champions-manifest.json': '9cb6ce8dffcf673e0842b420b2fc26008c9722c945e9196e1cb5a2efeefc2bf7',
    'lanes/champion-lean-build/project/Champion/EFA303/Meaning.lean': '7c8d1171c84d1179f2846df73550b03c836ee1582586df1b7119fc709a756efe',
    'lanes/champion-lean-build/project/Champion/EFA303/Proof/FoundationTerms.lean': '42e49abe865c53fe91ff404444a75745d71e05592248e42181aa1632e9065690',
    'lanes/bb196-lean-build/pa196/vendor/Foundation/Foundation/Syntax/Predicate/Term.lean': 'fea7270326961661e20a9aa04c831ec4154c3e2a89caf9fa15caa3f7d371d9ce',
    'lanes/bb196-lean-build/pa196/vendor/Foundation/Foundation/Syntax/Predicate/Rew.lean': '91ba048771ec87cf5251e1ccd43b7355f204338cd279aad30cce8fb25256bbce',
}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def uncomment(text):
    out, depth, i = [], 0, 0
    while i < len(text):
        if text[i:i+2] == '/-':
            depth += 1
            i += 2
        elif depth and text[i:i+2] == '-/':
            depth -= 1
            i += 2
        elif depth:
            if text[i] == '\n':
                out.append('\n')
            i += 1
        elif text[i:i+2] == '--':
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    assert not depth
    return ''.join(out)

def main():
    start = time.perf_counter()
    for path, expected in PINS.items():
        assert sha(ROOT / path) == expected, path
    manifest = json.loads((ROOT / 'targets/champions-manifest.json').read_text())
    forbidden = {a[k] for a in manifest['anchors'] for k in ['module', 'provider_module']}
    for item in manifest['anchors']:
        assert sha(ROOT / item['path']) == item['full_file_sha256'], item['path']
        assert item['state'] == 'DRAFT_SORRY'
    for item in manifest['definitions']:
        assert sha(ROOT / item['path']) == item['sha256'], item['path']
    closure, external = {}, set()
    def visit(path):
        relative = path.relative_to(ROOT).as_posix()
        if relative in closure:
            return
        source = uncomment(path.read_text(encoding='utf-8-sig'))
        assert source.lstrip().startswith('module'), relative
        assert not re.search(r'\b(sorry|sorryAx|admit)\b', source), relative
        assert not re.search(r'^\s*(?:public\s+)?axiom\s', source, re.M), relative
        imports = re.findall(r'^\s*(?:public\s+)?import\s+([\w.]+)', source, re.M)
        assert not forbidden.intersection(imports), relative
        closure[relative] = {'sha256': sha(path), 'imports': imports}
        for name in imports:
            if name.startswith('Champion.'):
                visit(PROJECT / (name.replace('.', '/') + '.lean'))
            else:
                external.add(name)
    visit(ROOT / HELPER)
    cleaned = uncomment((ROOT / HELPER).read_text())
    assert not re.search(r'^\s*(?:def|abbrev|inductive|structure|axiom)\b', cleaned, re.M)
    exports = re.findall(r'^theorem\s+(\w+)', cleaned, re.M)
    assert exports == ['readTerm_rewrite_subst', 'readTerm_rewrite_subst_empty',
                       'rewrite_encodeTerm_subst', 'readTerm_rewrite_encodeTerm']
    seconds = time.perf_counter() - start
    assert seconds < 25
    print(json.dumps({
        'verdict': 'SOURCE_REVIEW_PASS_PENDING_LEAN',
        'mechanical_check_scope': 'independent identity, frozen bytes, actual Champion import closure and textual hygiene',
        'mathematical_review': 'direct constructor/definition/binder/consumption review in independent-review.txt',
        'seconds': seconds,
        'pins': PINS,
        'review_sha256': sha(OWNED / 'independent-review.txt'),
        'reviewer_script_sha256': sha(Path(__file__).resolve()),
        'binder_counts': {'SOURCE': 18, 'TYPING': 1, 'STANDING': 0, 'RULED': 0, 'EXCESS': 0},
        'exports': ['EFA1.FoundationSyntax.' + x for x in exports],
        'checked_champion_closure': closure,
        'external_imports_not_recursively_certified': sorted(external),
        'frozen_anchor_hashes_match': len(manifest['anchors']),
        'frozen_definition_hashes_match': len(manifest['definitions']),
        'dependency_FoundationTerms': 'SOURCE_READY_NOT_COMPILED; packet71 recorded unsubmitted',
        'new_helper_elaboration': 'NOT_RUN',
        'new_helper_axiom_closure': 'NOT_RUN',
        'formula_capture_avoidance': 'OUTSIDE_THIS_TERM_HELPER; remains open',
        'LK_reflection_and_final_consumers': 'NOT_IMPLEMENTED_BY_THIS_PACKET',
        'producer_files_modified': False,
        'finite_test_replay': False,
        'builds': 0,
        'remote_actions': 0,
        'DRAFT_ANCHORS': [a['path'] for a in manifest['anchors']],
        'UNREGISTERED_SORRIES': {'count': 0, 'scope': 'checked Champion closure, textual only'},
        'DRAFT_IMPORT_VIOLATIONS': {'count': 0, 'scope': 'checked Champion closure'},
        'SEALED_THIS_TURN': []
    }, indent=2))

if __name__ == '__main__':
    main()
