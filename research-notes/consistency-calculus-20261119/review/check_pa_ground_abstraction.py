"""Bounded independent checks of the exact freshness lemma used by the proof."""
from pathlib import Path
import hashlib
import importlib.util
import json

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / 'pa' / 'sk_pa_calculus.py'
spec = importlib.util.spec_from_file_location('abstract_reference', SOURCE)
k = importlib.util.module_from_spec(spec)
spec.loader.exec_module(k)


def replace(t, name, value):
    if isinstance(t, str):
        return value if t == name else t
    return ('@', replace(t[1], name, value), replace(t[2], name, value))


def main():
    atoms = ['x', 'z', 'y', 'K', 'zero', 'mu', 'eq']
    small = atoms + [k.app(a, b) for a in atoms for b in atoms]
    trees = small + [k.app(a, b) for a in small for b in small]
    # Include nested abstractions beneath the choice operator explicitly.
    trees += [k.app('mu', k.abstract('y', k.app('eq', t, 'y'))) for t in small]
    values = ['zero', k.suc('zero'), k.app('mu', k.app('K', 'false'))]
    cases = 0
    for t in trees:
        for value in values:
            assert k.abstract('z', replace(t, 'x', value)) == replace(k.abstract('z', t), 'x', value)
            cases += 1
    # Freshness is a real hypothesis, not a property of arbitrary substitution.
    assert k.abstract('z', replace('x', 'x', 'z')) != replace(k.abstract('z', 'x'), 'x', 'z')
    out = {'status': 'PASS', 'fresh_substitution_cases': cases,
           'nonfresh_counterexample': {'u': 'x', 'replacement': 'z', 'abstracted_variable': 'z'},
           'scope': 'exact syntactic bracket-substitution identity; paper proof covers arbitrary terms; no complete ordinary-proof compiler or TM',
           'source_sha256': hashlib.sha256(SOURCE.read_bytes()).hexdigest()}
    (ROOT / 'review/pa-ground-abstraction-independent.json').write_text(json.dumps(out, indent=2) + '\n')
    print(json.dumps(out))


if __name__ == '__main__':
    main()
