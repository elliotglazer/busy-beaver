"""Independently replay NF192 arithmetic decoder contracts, without Lean.

Read-only inputs. This checks finite word dispatch, NOT the complete runtime,
the calculus, the internal comparison, or a new machine. The explicit window
check makes a passing dispatch valid for arbitrary tape outside that window.
"""
from pathlib import Path
from collections import Counter, defaultdict
from functools import lru_cache
import hashlib
import json

INPUT = Path('C:/Users/glaze/Documents/Codex/2026-11-18/logical-independence-audit/NF192-sources')
OUT = Path(__file__).resolve().parent / 'nf-backend-analysis'


def load():
    raw = (INPUT / 'machine/NF_192_countdown.tm').read_bytes()
    source = (INPUT / 'machine/countdown.sites.json').read_bytes()
    assert hashlib.sha256(raw).hexdigest() == 'ee1391964b35c7ad2f0db90305a84e09c6523f73f3dce6c4f31a182aa270d565'
    assert hashlib.sha256(source).hexdigest() == 'b991565b82033c133e1f2b4618dfe32d1e7ff1ef02e8e18620a2dfdccb5307aa'
    rows = {}
    for line in raw.decode().splitlines():
        if line.startswith('#') or not line.strip():
            continue
        q, b, w, direction, target = line.split()
        assert (q, int(b)) not in rows
        assert direction in ('L', 'R') and b in ('0', '1') and w in ('0', '1')
        rows[q, int(b)] = (int(w), 1 if direction == 'R' else -1, target)
    states = {q for q, b in rows}
    assert len(states) == 192
    assert set(rows) == {(q, b) for q in states for b in (0, 1)}
    assert {z for w, d, z in rows.values()} - states == {'halt'}
    return rows, json.loads(source)


def tree_of(sites):
    leaves = {p: (op, r) for p, op, r in sites}
    assert len(leaves) == len(sites)
    def visit(p):
        if p in leaves:
            return leaves[p]
        assert any(q.startswith(p) for q in leaves), p
        return visit(p+'0'), visit(p+'1')
    return visit('')


def is_leaf(t):
    return isinstance(t[0], str)


def decoder_roles(table, tree):
    roles = defaultdict(set)
    footprints = set()
    failures = []
    def walk(node, prefix, q):
        if is_leaf(node):
            return
        roles[q].add(node)
        for bit, child in enumerate(node):
            if is_leaf(child):
                continue
            tape = {-1: 1, **{i:int(v) for i,v in enumerate(prefix+str(bit))}}
            before = tape.copy()
            h = len(prefix)
            state = q
            for _ in range(128):
                if h == len(prefix)+1:
                    break
                if h not in tape or (state, tape[h]) not in table:
                    failures.append([prefix, bit, 'outside-known-prefix', state, h])
                    return
                key = state, tape[h]
                footprints.add(key)
                w, d, state = table[key]
                tape[h] = w
                h += d
            else:
                failures.append([prefix, bit, 'fuel'])
                return
            if tape != before:
                failures.append([prefix, bit, 'tape-changed'])
                return
            walk(child, prefix+str(bit), state)
    walk(tree, '', 'd:0')
    return roles, footprints, failures


SELECTORS = ['k:22','k:25','k:51','k:32','k:48','k:55','k:60','k:33','k:36']


def dispatch(table, path, op, arg, phase, end_bit):
    bits = [1, *map(int, path)]
    input_word = bits + ([0,0] if phase == 0 else [1,1] if phase == 1 else [0,1]) + [end_bit]
    expected = bits + [0, int(phase == 1), end_bit]
    h = len(path)-4 if phase == 3 else 1
    final_h = len(path)+2 if phase < 2 else len(path)+3
    target = (('k:49' if op == 'CI' else 'k:24') if phase == 0 else
              SELECTORS[arg] if phase == 1 else ('k:64' if op == 'CI' else 'k:0'))
    tape = input_word[:]
    q = 'd:0'
    used = []
    for steps in range(129):
        if steps and q == target and h == final_h and tape == expected:
            return {'ok':True, 'steps':steps, 'rows':used}
        if steps == 128 or not 0 <= h < len(tape) or (q, tape[h]) not in table:
            return {'ok':False, 'steps':steps, 'state':q, 'head':h, 'tape':tape,
                    'target':target, 'target_head':final_h, 'expected':expected}
        key = q,tape[h]
        used.append(key)
        w, d, q = table[key]
        tape[h] = w
        h += d
    raise AssertionError('unreachable')


def main():
    table, sites = load()
    tree = tree_of(sites)
    nodes = set()
    def collect(t):
        if t in nodes:
            return
        nodes.add(t)
        if not is_leaf(t):
            collect(t[0]); collect(t[1])
    collect(tree)
    roles, prefix_rows, prefix_failures = decoder_roles(table, tree)
    counts = Counter()
    visits = Counter()
    by_phase = defaultdict(set)
    failed = []
    max_steps = 0
    for i,(path,op,arg) in enumerate(sites):
        if op not in ('CI','CD'):
            continue
        for phase in range(4):
            if phase == 3 and not (op == 'CD' and len(path) >= 5 and path.endswith('00000')):
                continue
            for end_bit in (0,1):
                result = dispatch(table,path,op,arg,phase,end_bit)
                counts[phase] += 1
                if not result['ok']:
                    failed.append({'site':i,'phase':phase,'end_bit':end_bit,**result})
                else:
                    max_steps = max(max_steps,result['steps'])
                    visits.update(result['rows'])
                    by_phase[phase].update(result['rows'])
    states = {q for q,b in table}
    decoder_states = set(roles)
    dag_internal = {n for n in nodes if not is_leaf(n)}
    runtime_edges = [[q,b,w,d,z] for (q,b),(w,d,z) in sorted(table.items())
                     if q not in decoder_states and z in decoder_states]
    report = {
        'status':'PASS_FINITE_DISPATCH_ONLY' if not failed and not prefix_failures else 'FAIL',
        'scope':'Independent bounded finite-word replay of all arithmetic phases and decoder prefixes. Not complete runtime or a new construction.',
        'table_sha256':hashlib.sha256((INPUT/'machine/NF_192_countdown.tm').read_bytes()).hexdigest(),
        'source_sha256':hashlib.sha256((INPUT/'machine/countdown.sites.json').read_bytes()).hexdigest(),
        'working_states':len(states), 'source_leaves':len(sites),
        'source_unique_nodes':len(nodes), 'source_unique_internal_nodes':len(dag_internal),
        'source_unique_opcodes':sorted([list(n) for n in nodes if is_leaf(n)]),
        'decoder_states':len(decoder_states), 'states_without_decoder_role':len(states-decoder_states),
        'represented_internal_nodes':len(set().union(*roles.values())),
        'prefix_rows_used':len(prefix_rows), 'prefix_failures':prefix_failures,
        'phase_cases':dict(counts), 'phase_max_steps':max_steps,
        'phase_rows_used':{str(p):len(rs) for p,rs in by_phase.items()},
        'phase_rows_union':len(visits), 'phase_failures':failed,
        'nondecoder_to_decoder_edges':runtime_edges,
        'decoder_role_aliases':{q:len(rs) for q,rs in sorted(roles.items()) if len(rs)>1},
        'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    OUT.mkdir(exist_ok=True)
    (OUT/'receipt.json').write_text(json.dumps(report,indent=2)+'\n')
    (OUT/'arithmetic-phase-footprint.json').write_text(json.dumps([
        {'state':q,'read':b,'write':table[q,b][0],'direction':table[q,b][1],
         'target':table[q,b][2],'visits':v}
        for (q,b),v in sorted(visits.items())],indent=2)+'\n')
    print(json.dumps(report,indent=2))


if __name__ == '__main__':
    main()
