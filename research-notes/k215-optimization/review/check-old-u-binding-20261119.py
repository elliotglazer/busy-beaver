"""Pinned whole-formula binding check; no native proof or numeric expansion."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime, timezone
import ast, hashlib, json, sys, time

W = Path(__file__).resolve().parents[1]
START = time.monotonic()
CAP = 49000
SOURCE = W / 'lanes/integration/q-old-output-pt-source-review/review_source_v2.py'
PIN = '9d15f4b84a42a033834fb01e20d41af8c19727c4ac7b36486938ae5b71845a1c'

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def budget():
    assert time.monotonic() - START < 23, 'time cap'

assert digest(SOURCE) == PIN
prefix = []
for statement in ast.parse(SOURCE.read_text(encoding='utf-8')).body:
    if isinstance(statement, ast.Assign) and any(isinstance(x, ast.Name) and x.id == 'roots' for x in statement.targets):
        break
    prefix.append(statement)
else:
    raise AssertionError('source boundary missing')
g = {'__file__': str(SOURCE)}
exec(compile(ast.Module(body=prefix, type_ignores=[]), str(SOURCE), 'exec'), g)
t = g['t']
canon = []
intern = {}
contexts = 0

def node(row):
    if row not in intern:
        assert len(canon) < CAP
        intern[row] = len(canon)
        canon.append(row)
    return intern[row]

def label(j):
    row = t[j]
    assert len(row) == 2 and row[0] == 'NUM'
    assert type(row[1]) is int and row[1] > 0
    return row[1]

def operand(v, stack):
    try:
        return ('bound', stack.index(v))
    except ValueError:
        return ('free', v)

@lru_cache(None)
def db(j, stack=()):
    global contexts
    contexts += 1
    assert contexts < CAP, 'context cap'
    budget()
    row = t[j]
    if row[0] == 'NUM':
        assert row == ('NUM', 1), 'non-F formula numeral'
        return node(('F',))
    assert len(row) == 3
    if row[0] == 'I':
        return node(('I', db(row[1], stack), db(row[2], stack)))
    if row[0] == 'Q':
        return node(('Q', db(row[2], (label(row[1]),) + stack)))
    assert row[0] == 'R', 'nonpositive relational grammar'
    return node(('R', operand(label(row[1]), stack), operand(label(row[2]), stack)))

@lru_cache(None)
def canonical_free(j):
    row = canon[j]
    if row[0] == 'F': return frozenset()
    if row[0] == 'R': return frozenset(v for kind, v in row[1:] if kind == 'free')
    if row[0] == 'Q': return canonical_free(row[1])
    return canonical_free(row[1]) | canonical_free(row[2])

@lru_cache(None)
def canonical_hash(j):
    row = canon[j]
    if row[0] == 'I': payload = ['I', canonical_hash(row[1]), canonical_hash(row[2])]
    elif row[0] == 'Q': payload = ['Q', canonical_hash(row[1])]
    else: payload = row
    return hashlib.sha256(json.dumps(payload, separators=(',', ':')).encode()).hexdigest()

pairs = []
for k, (s, d) in enumerate(zip(g['SIDS'], g['TIDS'])):
    pairs.append(('Gamma' + str(k), g['ar'](s), g['cr'](d), 'C1', s, 'specialized_C2', d, [1,17]))
assert g['f2'][3] == g['cr'](1071) and g['f1'][3] == g['ar'](7436)
pairs.extend([
    ('P0', g['ar'](7385), g['cr'](1065), 'C1', 7385, 'specialized_C2', 1065, [1,17]),
    ('output_PT', g['ar'](7457), g['cr'](1111), 'C1', 7457, 'specialized_C2', 1111, [1,42]),
    ('whole_U', g['ar'](18676), g['cr'](4047), 'C1', 18676, 'specialized_C2', 4047, [1,27]),
    ('input_PS_reverse', g['cr'](1071), g['ar'](7436), 'specialized_C2', 1071, 'C1', 7436, [1,40]),
])
results = []
for name, a, b, side_a, raw_a, side_b, raw_b, expected_free in pairs:
    da, dbb = db(a), db(b)
    assert da == dbb, name + ' binding mismatch'
    free = sorted(canonical_free(da))
    assert free == sorted(g['fv'](a)) == sorted(g['fv'](b)) == expected_free, name + ' free mismatch'
    results.append({'name': name, 'source': {'document': side_a, 'raw_term': raw_a}, 'target': {'document': side_b, 'raw_term': raw_b}, 'positive_R_I_Q_F': True, 'binding_identical': True, 'literal_free_labels': free, 'canonical_sha256': canonical_hash(da), 'source_max_label': max(g['labels'](a)), 'target_max_label': max(g['labels'](b))})

controls = []
def different(name, a, b):
    assert db(a) != db(b), 'corruption accepted: ' + name
    controls.append(name)

def malformed(name, a):
    try: db(a)
    except AssertionError as e:
        assert str(e) not in ('context cap', 'time cap')
        controls.append(name)
    else: raise AssertionError('malformed accepted: ' + name)

Q, R, I, F = g['Q'], g['R'], g['I'], g['F']
assert db(Q(2,R(1,2))) == db(Q(3,R(1,3)))
assert db(Q(2,Q(2,R(1,2)))) == db(Q(4,Q(5,R(1,5))))
different('free-label permutation with unchanged free set', R(1,17), R(17,1))
different('nearest binder swapped', Q(2,Q(3,R(2,3))), Q(2,Q(3,R(3,2))))
different('shadowed occurrence attached to outer binder', Q(2,Q(2,R(1,2))), Q(4,Q(5,R(1,4))))
different('free operand captured', Q(2,R(1,2)), Q(1,R(1,1)))
different('implication direction reversed', I(R(1,17),R(17,1)), I(R(17,1),R(1,17)))
different('Gamma union changed to intersection', g['ca'][2], g['ca'][3])
different('Gamma composition endpoint changed', g['ca'][8], g['ca'][9])
cs = [g['cb'][1], g['cb'][0]] + g['cb'][2:]
wrong_p0 = cs[-1]
for a in reversed(cs[:-1]): wrong_p0 = g['AND'](a, wrong_p0)
different('P0 conjunct order exchanged', g['p2'], wrong_p0)
wrong_filter = g['AD'](6,g['AD'](7,g['IFF'](g['APP'](27,6,7),g['APP'](20,6,7))))
@lru_cache(None)
def replace(j):
    if j == g['fil']: return wrong_filter
    row = t[j]
    if row[0] in ('NUM','R'): return j
    if row[0] == 'I': return I(replace(row[1]),replace(row[2]))
    return Q(label(row[1]),replace(row[2]))
changed = replace(g['ca'][0])
assert changed != g['ca'][0]
different('ambient App17 filter removed', g['ca'][0], changed)
malformed('zero binder', Q(0,R(1,2)))
malformed('zero relational operand', R(0,1))
malformed('R00 alias mistaken for protected F', R(0,0))
malformed('NUM0 mistaken for formula', g['N'](0))
malformed('primitive E admitted as positive relational syntax', g['mk']('E',g['N'](1),g['N'](2)))

budget()
report = {'status': 'ROOT_WHOLE_OLD_U_BINDING_SOURCE_PASS', 'utc': datetime.now(timezone.utc).isoformat(), 'script_sha256': digest(Path(__file__)), 'source_reader_sha256': PIN, 'inputs': g['inputs'], 'pairs': results, 'negative_controls': controls, 'positive_controls': 2, 'contexts': contexts, 'canonical_nodes': len(canon), 'working_source_nodes': len(t), 'elapsed_seconds': time.monotonic()-START, 'scope': 'Exact whole-formula source binding equality, including free labels and every domain/filter connective. No native packet generation, inference replay, theorem consumption, machine proof, or kernel claim.'}
raw = (json.dumps(report, indent=2)+'\n').encode()
assert len(raw) < 3*1048576 and len(canon) < 50000 and len(t) < 50000
output = W / 'review/old-u-binding-root-review-20261119.json'
with output.open('xb') as f: f.write(raw)
print(json.dumps({'status': report['status'], 'receipt': str(output), 'sha256': digest(output), 'pair_count': len(results), 'contexts': contexts, 'canonical_nodes': len(canon), 'controls': len(controls), 'seconds': report['elapsed_seconds']}))
