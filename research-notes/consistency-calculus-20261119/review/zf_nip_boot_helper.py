"""Find a single existing helper action implementing both warm nip and boot.

Uses the reviewed symbolic register-box executor for the return instruction,
then an independent literal blank-tape simulation. Not a complete certificate.
"""
from pathlib import Path
from types import SimpleNamespace
import json
import time

HERE = Path(__file__).resolve().parent
ZF = HERE.parent / 'zf'
ns = {'__file__': str(ZF / 'full_runtime_baseline.py')}
prefix = (ZF / 'full_runtime_baseline.py').read_text().split('start=time.monotonic();fail=[]')[0]
exec(compile(prefix, 'reviewed_symbolic_setup', 'exec'), ns)
base, native, rt = (ns[k] for k in ('base', 'native', 'rt'))
BIT, RUN, BOX, NONE, step, norm, normL = (rt[k] for k in ('BIT', 'RUN', 'BOX', 'NONE', 'step', 'norm', 'normL'))
ENTRY = ns['ENTRY']
native_table = {(native(q), b): (w, d, native(t)) for (q, b), (w, d, t) in base.items()}
path, target_path = '101011', '110'
initial = (ENTRY, False, (BIT(1),), tuple(BIT(int(x)) for x in path) + (RUN(0, 1, 48-len(path)), BIT(1), BOX(NONE)))
target = norm(tuple(BIT(int(x)) for x in target_path) + (RUN(0, 1, 48-len(target_path)), BIT(1), BOX(('plain', ('none',)))))


def symbolic(action):
    table = dict(native_table)
    w, d, q = action
    table[native(17), 1] = (w, d, native(q))
    rt['b'] = SimpleNamespace(T=table)
    conf, moved = initial, False
    try:
        for tick in range(500):
            if moved and conf[:2] == (ENTRY, False) and normL(conf[2]) == normL((BIT(1),)) and norm(conf[3]) == target:
                return tick
            conf, did = step(conf, None, [])
            moved |= did
    except (ValueError, KeyError, AssertionError):
        return None
    return None


def literal(table, limit, reference=None):
    q, head, ones = 0, 0, set()
    for tick in range(limit+1):
        if reference is not None and (q, head, ones) == reference:
            return {'status': 'exact_frame', 'steps': tick}
        if q == 209:
            return {'status': 'halts', 'steps': tick}
        if tick == limit:
            return (q, head, ones) if reference is None else {'status': 'step_limit', 'steps': tick}
        w, d, q = table[q, int(head in ones)]
        if w:
            ones.add(head)
        else:
            ones.discard(head)
        head += d


def main():
    reference = literal(base, 58616)
    assert isinstance(reference, tuple) and reference[0] == 74
    begin = time.monotonic()
    tried, warm = 0, []
    for q in sorted({s for s, b in base} | {209}):
        for w in (0, 1):
            for d in (-1, 1):
                action = w, d, q
                tried += 1
                ticks = symbolic(action)
                if ticks is None:
                    continue
                table = dict(base)
                table[17, 1] = action
                warm.append({'action': action, 'symbolic_steps': ticks,
                             'startup': literal(table, 150000, reference)})
    result = {'trial_count': tried, 'changed_row': [17, 1],
              'symbolic_fuel': 500, 'blank_step_bound': 150000,
              'return_path': path, 'return_target_path': target_path,
              'warm_contract_survivors': warm,
              'full_runtime_checked': False,
              'seconds': time.monotonic()-begin}
    (HERE / 'zf-nip-boot-helper-receipt.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
