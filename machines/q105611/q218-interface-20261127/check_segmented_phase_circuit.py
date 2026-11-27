"""Check the uniform circuit producer against two genuine raw binary tables."""
from dataclasses import replace
import json
from pathlib import Path

from segmented_circuit_history import Invalid, check
from segmented_phase_circuit import Layout, compile_diagram, from_packed

HERE = Path(__file__).resolve().parent


def donor(name):
    data = json.loads((HERE/name).read_text())
    layout = Layout(**{k:data[k] for k in Layout.__dataclass_fields__})
    return data['packed'], layout


def loaded(layout, k, radius):
    cells = set(layout.immutable)
    for i in range(layout.header_width):
        if layout.last_address >> i & 1:
            cells.add(layout.home-3-i)
    symbols = []
    for slot in range(layout.stacks):
        symbols.append(1)
        if slot == layout.slot:
            n = k
            while n:
                symbols.append(2+(n&1))
                n >>= 1
    symbols.append(1)
    for i,s in enumerate(symbols):
        if s & 2:
            cells.add(layout.home+2*i)
        if s & 1:
            cells.add(layout.home+2*i+1)
    tape = sum(1 << (radius-c) for c in cells)
    return layout.phase, radius+layout.home-2, tape


def observe(table, radius, time_limit):
    q, pos, tape = 0, 0, 0
    rows = []
    while len(rows) <= time_limit:
        rows.append((q,radius+pos,tape))
        if q == len(table):
            return rows
        mask = 1 << (radius-pos)
        bit = int(bool(tape & mask))
        write, move, q = table[q][bit]
        tape = (tape | mask) if write else (tape & ~mask)
        pos += move
        assert -radius <= pos <= radius
    raise AssertionError('raw fixture did not halt within bound')


def positive(file, least, lengths):
    packed, layout = donor(file)
    q = from_packed(packed)
    radius, bound = 22, max(lengths)
    rows = observe(q,radius,sum(lengths))
    assert len(rows) == 1+sum(lengths)
    d = compile_diagram(packed,layout,least+2,bound,radius)
    assert [d.length.evaluate(j) for j in range(least+2)] == lengths
    t = 0
    for j, ell in enumerate(lengths):
        if j:
            assert rows[t] == loaded(layout,j-1,radius)
        for u in range(ell+1):
            assert d.fields(j,u,len(q)+1) == rows[t+u]
        t += ell
    code = d.code()
    assert check(q,code,sum(lengths)) == sum(lengths)
    return dict(table_states=len(q),first_accepting_candidate=least,
                segment_lengths=lengths,first_halt=t,all_rows_compared=t+len(lengths),
                length_gates=len(d.length.gates),row_gates=len(d.row.gates),
                witness_bits=code.bit_length(),ordinary_checker_accepted=True)


def main():
    one = 'segmented-raw-donor.json'
    three = 'segmented-raw-donor-three.json'
    first = positive(one,1,[143,162,56])
    second = positive(three,3,[149,204,324,260,120])
    packed,l = donor(one)
    table = from_packed(packed)
    rejected = []
    for name,layout,bound in [('clock_short',l,161),
                        ('missing_loader_cell',replace(l,immutable=l.immutable[1:]),162),
                        ('wrong_header',replace(l,last_address=0),162),
                        ('wrong_candidate_stack',replace(l,slot=1),162)]:
        d = compile_diagram(packed,layout,3,bound,22)
        try:
            check(table,d.code(),362)
        except Invalid as exc:
            rejected.append([name,str(exc)])
        else:
            raise AssertionError(name)
    huge = 1 << 200
    radius = 420
    wide = compile_diagram(packed,l,huge,3,radius)
    for j in (1,2,2**60,2**197+13,huge-1):
        assert wide.fields(j,0,len(table)+1) == loaded(l,j-1,radius)
    assert wide.fields(0,0,len(table)+1) == (0,radius,0)
    assert all(wide.length.evaluate(j) == 0 for j in (0,1,2**197+13))
    return dict(status='PASS',raw_tables=[first,second],rejected=rejected,
                large_index_only=dict(block_count_bits=huge.bit_length(),local_bound=3,
                    checked_start_rows=6,length_gates=len(wide.length.gates),
                    row_gates=len(wide.row.gates),is_complete_history=False))


if __name__ == '__main__':
    print(json.dumps(main(),sort_keys=True))
