"""Price the complete fixed template forest, excluding the proof driver."""
from collections import Counter
from pathlib import Path
import hashlib
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import sk_pa_calculus as k

LANES = Path('C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes')
sys.path.insert(0, str(LANES / 'emitter-sharing'))
import source_splice as sp

def balanced(trees):
    if len(trees) == 1:
        return trees[0]
    i = len(trees) // 2
    return balanced(trees[:i]), balanced(trees[i:])

def tokens(tree):
    if isinstance(tree, str):
        return [tree]
    return tokens(tree[1]) + tokens(tree[2]) + ['@']

def required_macros():
    import re
    file = LANES / 'formula-encoding/pa196-backend/upstream/PA196/Program.lean'
    nodes = {}
    for name, body in re.findall(r'^def (\w+) : Tree := \.node (.+)$', file.read_text(), re.M):
        children = re.findall(r'\(\.leaf \(\.(?:inc|dec|breakTo|continueTo) \d+\)\)|\(\.leaf \(\.halt\)\)|\b(?:node|x)\d+\b', body)
        assert len(children) == 2
        def parse(child):
            if child in nodes:
                return nodes[child]
            op, reg = re.fullmatch(r'\(\.leaf \(\.(\w+)(?: (\d+))?\)\)', child).groups()
            return {'inc':'CI','dec':'CD','breakTo':'CB','continueTo':'CC','halt':'CH'}[op], int(reg) if reg else None
        nodes[name] = tuple(parse(child) for child in children)
    inc = ('CI', 1)
    two = (inc, inc)
    def shorten(t):
        if t == (two, two):
            return two
        if sp.leaf(t):
            return t
        return tuple(shorten(x) for x in t)
    return {'@': shorten(nodes['node65']), 'a':nodes['node58'],
            'b':nodes['node55'], 'c':nodes['node70']}, nodes['node49']

def price(basis):
    macros, zero = required_macros()
    count = Counter(x for row in basis.values() for x in tokens(row) if x not in macros)
    for i, (name, _) in enumerate(count.most_common()):
        macros[name] = sp.serial([zero] + [('CI', 1)] * (2*i+1))
    emitters = [balanced([macros[x] for x in tokens(row)]) for row in basis.values()]
    tree = balanced(emitters)
    assert sp.boundary(tree) == (0, 0, False)
    raw = (json.dumps(sp.sites(tree), separators=(',', ':')) + '\n').encode()
    return dict(rows=len(basis), **sp.metrics(tree), sha256=hashlib.sha256(raw).hexdigest())

def descent_basis():
    basis = {key:t for key,t in k.BASIS.items() if key not in
             ('eq_refl', 'all_elim', 'all_intro_witness', 'induction')}
    p = 'a'
    d = k.app('mu', p)  # Reuse the old type signature; the interpretation changes.
    base = k.app(p, 'zero')
    basis['descent_previous'] = k.imp(base, k.app(p, d))
    basis['descent_universal'] = k.imp(base, k.imp(k.app(p, k.suc(d)), k.app(p, 'b')))
    return basis

if __name__ == '__main__':
    baseline = price(k.BASIS)
    assert (baseline['dag_nodes'], baseline['leaf_occurrences']) == (238, 5858)
    revised = descent_basis()
    for row in revised.values():
        k.TypeCheck().formula(row, True)
    out = {'baseline':baseline, 'descent':price(revised), 'basis':revised}
    (HERE / 'descent-price.json').write_text(json.dumps(out, indent=2) + '\n')
    print(out['baseline'], out['descent'])
