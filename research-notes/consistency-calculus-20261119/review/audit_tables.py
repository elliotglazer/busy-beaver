"""Independent finite-table validation; no semantic claims from reachability alone.

Optional --mapping certifies an exact one-step table homomorphism. With
start/halt respected this is an induction proof of equal tape/head traces.
"""
from pathlib import Path
import argparse, hashlib, json

def read_table(path):
    raw = Path(path).read_bytes()
    rows, start = {}, '0'
    for line in raw.decode('utf-8-sig').splitlines():
        if line.startswith('#! start '):
            start = line.split()[-1]
        if not line.strip() or line.startswith('#'):
            continue
        fields = line.split()
        if len(fields) != 5:
            raise ValueError(('bad row', fields))
        state, symbol, write, move, nxt = fields
        assert symbol in ('0', '1') and write in ('0', '1') and move in ('L', 'R')
        assert (state, symbol) not in rows, ('duplicate', state, symbol)
        rows[state, symbol] = (write, move, nxt)
    states = {s for s, _ in rows}
    assert start in states, ('missing start', start)
    assert all((s, b) in rows for s in states for b in ('0', '1'))
    targets = {row[2] for row in rows.values()}
    halts = targets - states
    assert len(halts) == 1, ('must declare one terminal target', halts)
    reached, work = set(), [start]
    while work:
        state = work.pop()
        if state in reached or state in halts:
            continue
        reached.add(state)
        work.extend(rows[state, b][2] for b in ('0', '1'))
    receipt = dict(path=str(Path(path).resolve()), sha256=hashlib.sha256(raw).hexdigest(),
                   bytes=len(raw), start=start, halt=next(iter(halts)),
                   working_states=len(states), rows=len(rows),
                   graph_reachable_states=len(reached), graph_unreachable=sorted(states-reached))
    return rows, receipt

def compare(old_path, new_path, mapping_path):
    old, a = read_table(old_path)
    new, b = read_table(new_path)
    mapping = json.loads(Path(mapping_path).read_text())
    assert set(mapping) == {s for s, _ in old} | {a['halt']}
    assert mapping[a['start']] == b['start']
    assert mapping[a['halt']] == b['halt']
    assert all(mapping[s] != b['halt'] for s, _ in old)
    for (s, bit), (w, d, t) in old.items():
        assert new[mapping[s], bit] == (w, d, mapping[t]), ('transition mismatch', s, bit)
    return dict(old=a, new=b, exact_one_step_homomorphism=True,
                mapping_sha256=hashlib.sha256(Path(mapping_path).read_bytes()).hexdigest())

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('tables', nargs='+')
    parser.add_argument('--mapping')
    parser.add_argument('--out')
    args = parser.parse_args()
    if args.mapping:
        assert len(args.tables) == 2
        result = compare(*args.tables, args.mapping)
    else:
        result = [read_table(p)[1] for p in args.tables]
    rendered = json.dumps(result, indent=2)
    if args.out:
        Path(args.out).write_text(rendered+'\n')
    print(rendered)
