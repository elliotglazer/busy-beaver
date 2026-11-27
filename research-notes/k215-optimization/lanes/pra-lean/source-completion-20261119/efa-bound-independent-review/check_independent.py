"""Independent source-only pin/import audit; no compiler, replay or producer execution."""
from pathlib import Path
import hashlib
import json
import re
import time

OWNED = Path(__file__).resolve().parent
ROOT = OWNED.parents[3]
PROJECT = ROOT / 'lanes/champion-lean-build/project'
PRODUCER = 'lanes/efa-lean/source-completion-20261119/bound-term-operations/'
NEW_MODULES = {
 'Champion.EFA303.Proof.FoundationTermRenaming': PRODUCER + 'FoundationTermRenaming.lean',
 'Champion.EFA303.Proof.FoundationBoundTermSubstitution': PRODUCER + 'FoundationBoundTermSubstitution.lean',
}
PINS = {
 PRODUCER + 'FoundationTermRenaming.lean': 'f141f3d621226e6cb9a763fd429a1b1923cf947ec31e9bbdc3cad3c2f3497783',
 PRODUCER + 'FoundationBoundTermSubstitution.lean': 'defb3e41dc852749c819990d9e9310d4ad26f1c6d1931f340dcd1edba12bf6b1',
 PRODUCER + 'source-proof-audit.txt': '9896c863d110b4168f9cccf3627eaa55c9b0002150c2e07c822521c902816a86',
 PRODUCER + 'source-check.json': '172e5f7dad4d3538445971a54cd70547d376c4a1978b6d9815f6c33dd2106844',
 PRODUCER + 'input-pins.json': '37c4fee2dafa6cfaf5874fa9b98db6a04d7b1ce41882ca16b1f0aad7e842224c',
 'targets/champions-manifest.json': '9cb6ce8dffcf673e0842b420b2fc26008c9722c945e9196e1cb5a2efeefc2bf7',
 'lanes/champion-lean-build/project/Champion/EFA303/Meaning.lean': '7c8d1171c84d1179f2846df73550b03c836ee1582586df1b7119fc709a756efe',
 'lanes/champion-lean-build/project/Champion/EFA303/Proof/FoundationTerms.lean': '42e49abe865c53fe91ff404444a75745d71e05592248e42181aa1632e9065690',
 'lanes/bb196-lean-build/pa196/vendor/Foundation/Foundation/Syntax/Predicate/Term.lean': 'fea7270326961661e20a9aa04c831ec4154c3e2a89caf9fa15caa3f7d371d9ce',
 'lanes/bb196-lean-build/pa196/vendor/Foundation/Foundation/Syntax/Predicate/Rew.lean': '91ba048771ec87cf5251e1ccd43b7355f204338cd279aad30cce8fb25256bbce',
 'lanes/bb196-lean-build/pa196/vendor/Foundation/Foundation/Vorspiel/Matrix.lean': 'f41cc18b443a6564c108e8ea2b1b674b54c32ee4c7b41b5be0e247a9e59e0bf2',
 'lanes/bb196-lean-build/pa196/vendor/Foundation/Foundation/FirstOrder/Syntax/Classical/Rew.lean': '293ace9949601b5da9819313735b02993eefe0c93c929946446a5240de2c4e05',
 'lanes/bb196-lean-build/pa196/vendor/Foundation/Foundation/FirstOrder/LK/Basic.lean': '573adaf863f2238b8998c7280e02509b8e9a0e04424170e2b949f21a329f4cad',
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
    for path, expected in PINS.items(): assert sha(ROOT / path) == expected, path
    manifest = json.loads((ROOT / 'targets/champions-manifest.json').read_text())
    forbidden = {a[k] for a in manifest['anchors'] for k in ['module', 'provider_module']}
    for item in manifest['anchors']:
        assert sha(ROOT / item['path']) == item['full_file_sha256'], item['path']
        assert item['state'] == 'DRAFT_SORRY' and item['proof_status'] == 'FROZEN_UNPROVED'
    for item in manifest['definitions']:
        assert sha(ROOT / item['path']) == item['sha256'], item['path']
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
            if name in NEW_MODULES: visit(ROOT / NEW_MODULES[name])
            elif name.startswith('Champion.'): visit(PROJECT / (name.replace('.', '/') + '.lean'))
            else: external.add(name)
    visit(ROOT / NEW_MODULES['Champion.EFA303.Proof.FoundationBoundTermSubstitution'])
    new_source = '\n'.join(uncomment((ROOT / p).read_text()) for p in NEW_MODULES.values())
    defs = re.findall(r'^def\s+(\w+)', new_source, re.M)
    theorems = re.findall(r'^theorem\s+(\w+)', new_source, re.M)
    assert defs == ['renameTerm'] and len(theorems) == 11
    assert not re.search(r'\bencodeTerm\b|Function.Injective', new_source)
    review = (OWNED / 'independent-review.txt').read_text()
    binder_rows = [line for line in review.splitlines()
        if re.match(r'^(renameTerm|renameTerm_id|renameTerm_comp|readTerm_\w+|q_subst_last) \|', line)]
    assert len(binder_rows) == 47
    assert sum(' | SOURCE | ' in line for line in binder_rows) == 38
    assert sum(' | TYPING | ' in line for line in binder_rows) == 9
    seconds = time.perf_counter() - start
    assert seconds < 25
    print(json.dumps({
      'verdict': 'SOURCE_REVIEW_PASS_PENDING_LEAN',
      'scope': 'one literal term definition and eleven term/rewrite equalities',
      'seconds': seconds,
      'pins': PINS,
      'review_sha256': sha(OWNED / 'independent-review.txt'),
      'reviewer_script_sha256': sha(Path(__file__).resolve()),
      'definition': 'EFA1.FoundationSyntax.renameTerm',
      'theorem_exports': ['EFA1.FoundationSyntax.' + t for t in theorems],
      'expanded_binder_counts_including_definition': {'SOURCE': 38, 'TYPING': 9, 'STANDING': 0, 'RULED': 0, 'EXCESS': 0},
      'checked_champion_closure': closure,
      'external_imports_not_recursively_certified': sorted(external),
      'frozen_anchor_hashes_match': len(manifest['anchors']),
      'frozen_definition_hashes_match': len(manifest['definitions']),
      'mathematical_review': 'independent direct source and constructor proof review; no finite replay',
      'arbitrary_terms': 'YES; no encoded-image premise',
      'noninjective_maps': 'YES; no inverse or injection premise',
      'freshness_verdict': 'necessary term readback conditions, consumed by proof',
      'last_index_and_q_verdict': 'correct distinct last-index removal and new-zero preservation',
      'formula_capture_and_eigenvariables': 'OUTSIDE_THIS_TERM_PACKET; remain open',
      'dependency_FoundationTerms': 'SOURCE_ONLY_PENDING_COMPILATION',
      'new_elaboration': 'NOT_RUN',
      'new_axiom_closure': 'NOT_RUN',
      'producer_files_modified': False,
      'producer_or_proof_replay': False,
      'builds': 0, 'remote_actions': 0, 'new_lean_definitions_by_reviewer': 0,
      'DRAFT_ANCHORS': [a['path'] for a in manifest['anchors']],
      'UNREGISTERED_SORRIES': {'count': 0, 'scope': 'checked Champion closure, textual only'},
      'DRAFT_IMPORT_VIOLATIONS': {'count': 0, 'scope': 'checked Champion closure'},
      'SEALED_THIS_TURN': []
    }, indent=2))

if __name__ == '__main__': main()
