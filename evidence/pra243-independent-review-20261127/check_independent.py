"""Independent audit of PRA243's four finite equational certificates.

This module imports no candidate implementation or checker. It reconstructs the
nine rules from the pinned paper. Additional tests check finite algebraic edge
cases; they do not implement or certify the paper's uniform cut elimination.
Run with Python -B. All writes remain beside this file.
"""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from itertools import product
import hashlib
import json

HERE = Path(__file__).resolve().parent
SOURCE = HERE / 'inputs' / 'pra243'
EXPECTED_PAPER = 'df8bdb201f090816920e10f9d0bb788d955cb17cd25d778bd057039b03efe843'
EXPECTED_SEEDS = '9c7f06eb86e730725ea37c35160929078c1a1e18b6a5a01dc6159f850c84a198'

class Invalid(ValueError):
    pass

def require(b, reason):
    if not b:
        raise Invalid(reason)

def integer(n):
    return type(n) is int and n >= 0

def tup(x, n=None):
    require(type(x) is tuple and (n is None or len(x) == n), 'tuple shape')
    return x

@lru_cache(None)
def function(f):
    tup(f)
    require(len(f) > 0, 'empty function')
    t = f[0]
    if t == 'zero':
        tup(f, 2); require(integer(f[1]), 'zero arity'); return f[1]
    if t == 'succ':
        tup(f, 1); return 1
    if t == 'proj':
        tup(f, 3)
        require(integer(f[1]) and integer(f[2]) and f[2] < f[1], 'projection index')
        return f[1]
    if t == 'comp':
        tup(f, 4); require(integer(f[1]), 'composition arity'); tup(f[3])
        m = function(f[2])
        require(m > 0 and len(f[3]) == m, 'normalized composition outer arity')
        require(all(function(g) == f[1] for g in f[3]), 'composition argument arity')
        return f[1]
    if t == 'rec':
        tup(f, 3); k = function(f[1])
        require(function(f[2]) == k + 2, 'recursion step arity')
        return k + 1
    raise Invalid('unknown function constructor')

def app(f, *args):
    return ('app', f, tuple(args))

def var(i):
    return ('var', i)

ZERO = app(('zero', 0))

def succ(t):
    return app(('succ',), t)

@lru_cache(None)
def syntax(t, context):
    require(integer(context) and context > 0, 'nonempty term context')
    tup(t)
    require(len(t) > 0, 'empty term')
    if t[0] == 'var':
        tup(t, 2); require(integer(t[1]) and t[1] < context, 'variable index')
    else:
        tup(t, 3); require(t[0] == 'app', 'term tag'); tup(t[2])
        require(function(t[1]) == len(t[2]), 'application arity')
        for u in t[2]:
            syntax(u, context)

def replace(t, images):
    if t[0] == 'var':
        return images[t[1]]
    return app(t[1], *(replace(u, images) for u in t[2]))

def endpoint(k, a, b):
    syntax(a, k); syntax(b, k)
    return (k, a, b)

def replay(rows):
    out = []
    histogram = Counter()
    def old(i):
        require(integer(i) and i < len(out), 'backward reference')
        return out[i]
    for row in rows:
        tup(row); require(len(row) > 0, 'empty rule'); tag = row[0]
        histogram[tag] += 1
        if tag == 'REFL':
            tup(row, 3); e = endpoint(row[1], row[2], row[2])
        elif tag == 'SYM':
            tup(row, 2); k, a, b = old(row[1]); e = endpoint(k, b, a)
        elif tag == 'TRANS':
            tup(row, 3); k, a, b = old(row[1]); j, c, d = old(row[2])
            require(k == j and b == c, 'transitivity middle'); e = endpoint(k, a, d)
        elif tag == 'CONG':
            tup(row, 4); _, k, f, refs = row; tup(refs)
            require(len(refs) == function(f), 'congruence arity')
            eqs = [old(i) for i in refs]
            require(all(eq[0] == k for eq in eqs), 'congruence context')
            e = endpoint(k, app(f, *(v[1] for v in eqs)), app(f, *(v[2] for v in eqs)))
        elif tag == 'SUBST':
            tup(row, 4); _, i, k, images = row; tup(images)
            j, a, b = old(i); require(len(images) == j, 'substitution domain')
            for t in images:
                syntax(t, k)
            e = endpoint(k, replace(a, images), replace(b, images))
        elif tag == 'DEF':
            tup(row, 4); _, k, f, args = row; tup(args)
            require(len(args) == function(f), 'definition arity')
            for t in args:
                syntax(t, k)
            if f[0] == 'zero':
                rhs = ZERO
            elif f[0] == 'proj':
                rhs = args[f[2]]
            elif f[0] == 'comp':
                rhs = app(f[2], *(app(g, *args) for g in f[3]))
            else:
                raise Invalid('definition needs zero, projection, or composition')
            e = endpoint(k, app(f, *args), rhs)
        elif tag in ('REC0', 'RECS'):
            tup(row, 4 if tag == 'REC0' else 5)
            k, f, params = row[1], row[2], row[-1]; tup(params)
            require(f[0] == 'rec' and len(params) + 1 == function(f), 'recursion parameters')
            for t in params:
                syntax(t, k)
            if tag == 'REC0':
                e = endpoint(k, app(f, ZERO, *params), app(f[1], *params))
            else:
                index = row[3]; syntax(index, k)
                e = endpoint(k, app(f, succ(index), *params), app(f[2], index, app(f, index, *params), *params))
        elif tag == 'GOODSTEIN':
            tup(row, 8); _, k, f, g, w, i, j, q = row
            require(integer(k) and k >= 2, 'Goodstein needs a parameter slot')
            syntax(f, k); syntax(g, k); syntax(w, k + 1)
            # The base drops the induction slot. The step leaves the context
            # unchanged. W's second slot is replaced by the current value.
            base = (ZERO,) + tuple(var(a) for a in range(k - 1))
            step = (succ(var(0)),) + tuple(var(a) for a in range(1, k))
            wf = (var(0), f) + tuple(var(a) for a in range(1, k))
            wg = (var(0), g) + tuple(var(a) for a in range(1, k))
            require(old(i) == endpoint(k - 1, replace(f, base), replace(g, base)), 'Goodstein base')
            require(old(j) == endpoint(k, replace(f, step), replace(w, wf)), 'Goodstein F step')
            require(old(q) == endpoint(k, replace(w, wg), replace(g, step)), 'Goodstein G step')
            e = endpoint(k, f, g)
        else:
            raise Invalid('unknown proof rule')
        out.append(e)
    return out, histogram

def unpack(data):
    objects = []
    for position, raw in enumerate(data['nodes']):
        require(type(raw) is list and len(raw) > 0, 'DAG entry')
        if raw[0] == 'T':
            require(all(integer(i) and i < position for i in raw[1:]), 'DAG backward reference')
            value = tuple(objects[i] for i in raw[1:])
        elif raw[0] == 'N':
            require(len(raw) == 2 and integer(raw[1]), 'DAG number'); value = raw[1]
        elif raw[0] == 'S':
            require(len(raw) == 2 and type(raw[1]) is str, 'DAG string'); value = raw[1]
        else:
            raise Invalid('DAG tag')
        objects.append(value)
    return objects

def exact_targets():
    # Fresh construction of the descriptions from the mathematical definitions.
    z = lambda k: ('zero', k)
    p = lambda k, j: ('proj', k, j)
    c = lambda k, outer, *inner: ('comp', k, outer, tuple(inner))
    r = lambda base, step: ('rec', base, step)
    S = ('succ',)
    pred = r(z(0), p(2, 0))
    add = r(p(1, 0), c(3, S, p(3, 1)))
    sub = r(p(1, 0), c(3, pred, p(3, 1)))
    n = r(c(0, S, z(0)), z(2))
    mul = r(z(1), c(3, add, p(3, 1), p(3, 2)))
    distance = c(2, add, c(2, sub, p(2, 0), p(2, 1)), c(2, sub, p(2, 1), p(2, 0)))
    equal = c(2, n, distance)
    x, y = var(0), var(1)
    return {
        'diagonal': endpoint(1, app(equal, x, x), succ(ZERO)),
        'right-zero': endpoint(1, app(equal, x, ZERO), app(n, x)),
        'successor-subtraction': endpoint(2, app(sub, succ(x), succ(y)), app(sub, x, y)),
        'equality-mask': endpoint(2, app(mul, app(equal, x, y), x), app(mul, app(equal, x, y), y))
    }

def edge_checks():
    checks = Counter()
    # The induction-witness step is a truth-table identity on four normalized
    # inputs. This checks the algebra, not the uniform proof compiler.
    for p0, pn, pn1, dn in product((0, 1), repeat=4):
        d = pn and not pn1
        ds = dn or d
        require((p0 and not pn1 and not ds) == ((p0 and not pn and not dn) and not pn1), 'R recurrence')
        checks['R_step_truth_rows'] += 1
    for bits_count in range(1, 13):
        for pseq in product((0, 1), repeat=bits_count):
            # Extend once so d at the final index is defined, including n=0.
            pseq = pseq + (0,)
            w = 0
            for index in range(bits_count):
                d_w = pseq[w] and not pseq[w+1]
                require(not (pseq[0] and not pseq[index]) or d_w, 'witness induction U_A')
                checks['induction_witness_positions'] += 1
                d_i = pseq[index] and not pseq[index+1]
                w = index if d_i else w
    # A symbolic mask reducer leaves the supplied F wholly uninterpreted.
    # Inputs include arity zero and nonempty arbitrary symbolic arguments.
    def mask(b, x):
        return ('zero',) if b == 0 else x
    for k in range(33):
        xs = tuple(('x', i) for i in range(k))
        for b in (0, 1):
            lhs = mask(b, ('opaque-F', xs))
            rhs = mask(b, ('opaque-F', tuple(mask(b, x) for x in xs)))
            require(lhs == rhs, 'opaque function mask')
            checks['opaque_mask_cases'] += 1
    # Nullary congruence and parameter-free recursion are legal source rows.
    require(replay([('CONG', 1, ('zero', 0), ())])[0][-1] == (1, ZERO, ZERO), 'nullary congruence')
    f = ('rec', ('zero', 0), ('proj', 2, 0))
    replay([('REC0', 1, f, ()), ('RECS', 1, f, var(0), ())])
    checks['nullary_congruence_and_unary_recursion'] = 3
    # Derive n=n with an unused parameter by Goodstein, then remove it.
    # F=G=n, W(n,u,a)=S(n). The returned base context has only the dummy a.
    rows = [('REFL', 1, ZERO), ('REFL', 2, succ(var(0))),
            ('GOODSTEIN', 2, var(0), var(0), succ(var(0)), 0, 1, 1),
            ('SUBST', 2, 1, (var(0), ZERO))]
    require(replay(rows)[0][-1] == (1, var(0), var(0)), 'dummy removal')
    checks['dummy_parameter_goodstein_rows'] = len(rows)
    return dict(checks)

def main():
    raw = (SOURCE / 'equation-seeds.json').read_bytes()
    paper = (SOURCE / 'protocol-a-candidate' / 'pra243.tex').read_bytes()
    require(hashlib.sha256(raw).hexdigest() == EXPECTED_SEEDS, 'seed binding')
    require(hashlib.sha256(paper).hexdigest() == EXPECTED_PAPER, 'paper binding')
    data = json.loads(raw); values = unpack(data); targets = exact_targets()
    require(set(data['seeds']) == set(targets), 'seed inventory')
    results = {}; all_tags = Counter(); mutation_count = 0
    for name, info in data['seeds'].items():
        rows = [values[i] for i in info['rows']]
        ends, histogram = replay(rows)
        require(integer(info['end']) and info['end'] < len(ends), 'seed end index')
        require(ends[info['end']] == targets[name] == values[info['endpoint']], 'exact seed endpoint')
        results[name] = {'rows': len(rows), 'rules': dict(histogram), 'exact_endpoint': True}
        all_tags.update(histogram)
        # Each changed rule tag is independently rejected at its actual position.
        # This checks rejection for every proof row without relying on endpoints.
        for i, row in enumerate(rows):
            damaged = rows[:i] + [('INVALID-RULE',) + row[1:]]
            try:
                replay(damaged)
            except Invalid:
                mutation_count += 1
            else:
                raise Invalid('bad rule accepted')
    controls = [
        [('SYM', 0)],
        [('REFL', 1, var(1))],
        [('CONG', 1, ('succ',), ())],
        [('DEF', 1, ('succ',), (ZERO,))],
        [('REFL', 1, ZERO), ('SUBST', 0, 1, ())],
        [('REFL', 1, ZERO), ('REFL', 1, succ(ZERO)), ('TRANS', 0, 1)],
        [('REC0', 1, ('rec', ('zero', 0), ('proj', 2, 0)), (ZERO,))],
        [('GOODSTEIN', 1, var(0), var(0), var(0), 0, 0, 0)],
        [('REFL', 1, ZERO), ('REFL', 2, var(0)),
         ('GOODSTEIN', 2, var(0), var(0), succ(var(0)), 0, 1, 1)],
        [('DEF', 1, ('comp', 1, ('zero', 0), ()), (var(0),))],
    ]
    for rows in controls:
        try:
            replay(rows)
        except Invalid:
            continue
        raise Invalid('malformed control accepted')
    result = {
        'paper_sha256': EXPECTED_PAPER, 'seed_sha256': EXPECTED_SEEDS,
        'independent_checker_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'imports_from_candidate': [], 'dag_nodes': len(values),
        'seeds': results, 'total_rows': sum(all_tags.values()), 'rule_histogram': dict(all_tags),
        'invalid_rule_mutations_rejected': mutation_count,
        'typed_negative_controls_rejected': len(controls), 'edge_checks': edge_checks(),
        'limitations': ['No Lean proof', 'No implementation of uniform cut elimination',
                        'No independent literal-machine replay in this review']
    }
    (HERE / 'receipt.json').write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8', newline='\n')
    print(json.dumps(result, indent=2))

if __name__ == '__main__':
    main()
