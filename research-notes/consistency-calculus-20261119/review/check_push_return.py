"""Independent source edit, literal row edit, and blank boot audit.

Does not import worker simulators or their frame parser. This is a finite
audit of the stated construction, not a replacement for unbounded proofs.
"""
from pathlib import Path
import hashlib
import json
import check_no_push_source as source

ROOT = Path(__file__).resolve().parent.parent
ZF = ROOT / 'zf'


def read_table(path):
    table = {}
    for line in path.read_text().splitlines():
        q, b, w, direction, target = line.split()
        key = int(q), int(b)
        assert key not in table
        assert direction in ('L', 'R')
        table[key] = int(w), 1 if direction == 'R' else -1, int(target)
    return table


def main():
    original_path, old = source.zf_original()
    new_path = ZF / 'push-return207.sites.json'
    new = json.loads(new_path.read_text())
    old_graph, new_graph = source.graph(old), source.graph(new)
    at = next(i for i, row in enumerate(old) if row[0] == '101011')
    donor = [i for i, row in enumerate(old) if row[0].startswith('1010101110')]
    assert donor == list(range(4302, 4321))
    assert old[at][1:] == ['CC', 3]
    expected = old[:at] + [old[i] for i in donor] + old[at+1:]
    assert [r[1:] for r in new] == [r[1:] for r in expected]
    shift = len(donor)-1

    def remap(i):
        return i if i <= at else i+shift

    retained_edges = 0
    for i, edges in enumerate(old_graph):
        if i == at:
            continue
        assert new_graph[remap(i)] == [remap(t) for t in edges]
        retained_edges += len(edges)
    push_edges = 0
    for offset, i in enumerate(donor):
        mapped = []
        for target in old_graph[i]:
            if donor[0] <= target <= donor[-1]:
                mapped.append(at+target-donor[0])
            else:
                assert target == donor[-1]+1
                mapped.append(at+len(donor))
        assert new_graph[at+offset] == mapped
        push_edges += len(mapped)

    candidate_path = ZF / 'push-return207.tm'
    candidate = read_table(candidate_path)
    baseline = read_table(ZF / 'baseline/data/zf207.tm')
    changed = [(key, baseline[key], candidate[key]) for key in baseline
               if baseline[key] != candidate[key]]
    assert set(candidate) == set(baseline)
    assert changed == [((17, 1), (0, -1, 94), (1, 1, 18))], changed
    states = {q for q, bit in candidate}
    assert len(states) == 207 and len(candidate) == 414
    assert all((q, bit) in candidate for q in states for bit in (0, 1))

    # Directly construct the claimed canonical tape, independently of the
    # worker's trace or register decoder. Unary fields encode n as 0 1^(n+1).
    head = -2
    expected_ones = {head-1}
    pc = 25
    address = new[pc][0]
    assert address == '100000'
    expected_ones.update(head+i for i, b in enumerate(address) if b == '1')
    gap = 60
    marker = head+gap
    expected_ones.add(marker)
    cursor = marker+1
    fields = [0, 0, 0, 0, 0, 0, 2, 0, 0] + [1]*38
    for n in fields:
        cursor += 1
        expected_ones.update(range(cursor, cursor+n+1))
        cursor += n+1

    q, h, ones = 0, 0, set()
    for tick in range(95210):
        assert q in states, ('premature halt', tick)
        w, direction, q = candidate[q, int(h in ones)]
        if w:
            ones.add(h)
        else:
            ones.discard(h)
        h += direction
    assert (q, h, ones) == (74, head, expected_ones)

    result = {
        'status': 'PASS_FINITE_SOURCE_TABLE_AND_NEW_BOOT_CHECKS',
        'candidate_sha256': hashlib.sha256(candidate_path.read_bytes()).hexdigest(),
        'source_sha256': hashlib.sha256(new_path.read_bytes()).hexdigest(),
        'original_source_sha256': hashlib.sha256(original_path.read_bytes()).hexdigest(),
        'states': len(states), 'rows': len(candidate),
        'changed_rows': changed, 'replacement_ordinal': at,
        'retained_control_edges_checked': retained_edges,
        'copied_push_edges_checked': push_edges,
        'blank_steps': 95210, 'final_control': q, 'final_head': h,
        'final_ones': sorted(ones), 'source_pc': pc, 'source_gap': gap,
        'physical_fields': fields,
        'scope': 'Independent finite edit and boot checks; full runtime uses separately reviewed symbolic contracts; command completeness requires the paper compiler.'
    }
    path = ROOT / 'review/push-return-independent.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ('final_ones','physical_fields')}, indent=2))


if __name__ == '__main__':
    main()
