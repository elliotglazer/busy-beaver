"""Exact production table binding for the segmented NAND producer.

prepare(least) computes the formal polynomial capacity but does not allocate it.
compile_diagram may be invoked explicitly with that capacity. The direct check
below deliberately builds just two physical steps for layout corroboration.
"""
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path

from segmented_phase_circuit import Layout, compile_diagram

SOURCE = Path(__file__).resolve().parent.parent/'q218-baseline-20261127'
PINS = {
    'q_ordinary_search.tm': '7899f44e3bb934c44c4d3fbc4b77b8d92f2a62a1644edfcf9144afeb5eaae590',
    'q_ordinary_search.actions.json': 'b344ba2e3a7cb886e2373dd83ea0143434106b51a8a498563cf82cc8bddd94d2',
    'q_ordinary_search.metadata.json': 'af8b3d0b68a7c79b398c8d68c5f5d5aa46dee4359243216c3d7eb190cf2d6cf6',
}


def read_pinned(name):
    raw = (SOURCE/name).read_bytes()
    if hashlib.sha256(raw).hexdigest() != PINS[name]:
        raise ValueError('production artifact identity changed: '+name)
    return raw


def load_table():
    m = json.loads(read_pinned('q_ordinary_search.metadata.json'))
    packed = json.loads(read_pinned('q_ordinary_search.actions.json'))
    c = m['canonical']
    literal = read_pinned('q_ordinary_search.tm').splitlines()
    if len(packed) != 2*m['workingStates'] or len(literal) != len(packed):
        raise ValueError('table length')
    for i, line in enumerate(literal):
        q, b, w, d, v = line.split()
        target = m['halt'] if v in (b'H',b'HALT') else int(v)
        if (int(q),int(b)) != divmod(i,2) or w not in (b'0',b'1') or d not in (b'L',b'R'):
            raise ValueError('printed table grammar')
        if not 0 <= target <= m['halt'] or 4*target+2*int(d==b'R')+int(w) != packed[i]:
            raise ValueError('printed and packed transition mismatch')
    layout = Layout(c['home'],tuple(c['leftDebris']),c['headerWidth'],c['previousAddress'],
                    c['control'],m['stacks'],c['candidateStack'])
    return packed,layout


@dataclass(frozen=True)
class Capacity:
    blocks: int
    local_bound: int
    radius: int


def prepare(least):
    if type(least) is not int or least < 0:
        raise ValueError('invalid candidate')
    n = least.bit_length()
    payload = 1000*(n+100)**2
    vm_ops = 10_000_000_000*(n+100)**6
    local = 100*(vm_ops+1)*(payload+279+15+10)+8683
    # Full canonical tape, loader and room for every subsequent local movement.
    radius = local + 1000 + 2*(n+279+3)
    return Capacity(least+2,local,radius)


def complete_from_least(least):
    """Full mathematical printer. Its fixed clock constants are intentionally large."""
    packed,layout = load_table()
    c = prepare(least)
    return compile_diagram(packed,layout,c.blocks,c.local_bound,c.radius)


def smoke():
    from check_segmented_phase_circuit import loaded
    packed,layout = load_table()
    blocks = 2**80+2
    radius = 772
    d = compile_diagram(packed,layout,blocks,2,radius)
    for j in (0,1,2,3,2**79+1,blocks-1):
        actual = (0,radius,0) if j==0 else loaded(layout,j-1,radius)
        for u in range(3):
            if d.fields(j,u,105612) != actual:
                raise AssertionError(('complete production row',j,u))
            if u==2:
                break
            q,h,tape = actual
            mask = 1 << (2*radius-h)
            act = packed[2*q+int(bool(tape&mask))]
            actual = act//4, h+(1 if act&2 else -1), ((tape|mask) if act&1 else (tape&~mask))
        if d.length.evaluate(j) != 0:
            raise AssertionError('two-step clock cannot finish this trial')
    return dict(status='PASS',states=len(packed)//2,table_rows=len(packed),
                local_bound=2,block_count_bits=blocks.bit_length(),radius=radius,
                production_rows_compared=18,row_gates=len(d.row.gates),
                length_gates=len(d.length.gates),complete_halting_witness=False,
                table_sha256=PINS['q_ordinary_search.tm'])


if __name__=='__main__':
    print(json.dumps(smoke(),sort_keys=True))
