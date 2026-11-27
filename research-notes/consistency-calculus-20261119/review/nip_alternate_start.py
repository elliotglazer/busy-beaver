"""Bounded literal blank-start search, independent of the source executors.

Seek the entire old canonical frame up to translation, not just a decoder
state or prefix. A match repairs only initialization, not command semantics.
"""
from pathlib import Path
import hashlib
import json
import time

ROOT = Path(__file__).resolve().parent.parent


def read(path):
    result = {}
    for line in path.read_text().splitlines():
        if not line.strip() or line.startswith('#'):
            continue
        q, b, w, d, target = line.split()
        assert d in ('L', 'R')
        key = int(q), int(b)
        assert key not in result
        result[key] = int(w), 1 if d == 'R' else -1, int(target)
    return result


def fixed_run(table, start, steps):
    state, head, ones = start, 0, set()
    for _ in range(steps):
        w, d, state = table[state, int(head in ones)]
        if w:
            ones.add(head)
        else:
            ones.discard(head)
        head += d
    return state, head, ones


def search(name, baseline, candidate, start, startup_steps, halt, limit=120000):
    qref, href, onesref = fixed_run(baseline, start, startup_steps)
    relative = {x - href for x in onesref}
    states = sorted({q for q, b in candidate})
    outcomes = []
    begin = time.monotonic()
    for initial in states:
        q, head, ones = initial, 0, set()
        blank_seen = set()
        status = 'step_limit'
        for tick in range(limit + 1):
            if q == qref and len(ones) == len(relative):
                if all(x + head in ones for x in relative):
                    status = 'exact_translated_frame'
                    break
            if q == halt:
                status = 'halted'
                break
            if not ones:
                if q in blank_seen:
                    status = 'translated_blank_cycle'
                    break
                blank_seen.add(q)
            else:
                blank_seen.clear()
            if tick == limit:
                break
            w, d, q = candidate[q, int(head in ones)]
            if w:
                ones.add(head)
            else:
                ones.discard(head)
            head += d
        outcomes.append({'start': initial, 'status': status, 'steps': tick,
                         'final_state': q, 'final_head': head,
                         'ones': len(ones)})
    return {'name': name, 'source': 'independent literal finite tape execution',
            'per_start_step_bound': limit, 'states_tested': len(states),
            'target_entry': qref, 'target_ones': len(relative),
            'target_relative_ones': sorted(relative),
            'baseline_original_start': start,
            'baseline_startup_steps': startup_steps,
            'matches': [r for r in outcomes if r['status'] == 'exact_translated_frame'],
            'outcomes': outcomes, 'seconds': time.monotonic() - begin}


def main():
    zf_path = ROOT / 'zf/baseline/data/zf207.tm'
    zf = read(zf_path)
    labels = [q for q in range(210) if q not in (126, 178)]
    zf = {(labels[q], b): (w, d, labels[t]) for (q, b), (w, d, t) in zf.items()}
    zfnip = dict(zf)
    assert zfnip[17, 1] == (0, -1, 94)
    zfnip[17, 1] = (0, -1, 127)
    pa_path = Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/formula-encoding/pa196-backend/native196.tm')
    pa = read(pa_path)
    panip = dict(pa)
    assert panip[18, 1] == (0, -1, 108)
    panip[18, 1] = (0, -1, 302)
    report = []
    for name, table, candidate, start, steps, halt, path in [
        ('ZF207_nip', zf, zfnip, 0, 58616, 209, zf_path),
        ('PA196_nip', pa, panip, 74, 58154, 254, pa_path),
    ]:
        result = search(name, table, candidate, start, steps, halt)
        result['baseline_sha256'] = hashlib.sha256(path.read_bytes()).hexdigest()
        report.append(result)
        print(json.dumps({k: v for k, v in result.items() if k not in ('outcomes', 'target_relative_ones')}), flush=True)
        (ROOT / 'review/nip-alternate-start-receipt.json').write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
