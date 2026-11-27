"""Finite, bounded fixtures for the machine-independent segmented arithmetic."""
from dataclasses import replace
import json
from segmented_circuit_history import Circuit, Diagram, Invalid, WorkBudget, check, gamma, width


def lookup(inputs, outputs, table):
    """Compile a finite look-up into constants/NAND using cached Shannon subtrees."""
    gates = [(0,), (1,)]
    zero, one = inputs, inputs + 1
    cache = {}

    def nand(a, b):
        key = tuple(sorted((a, b)))
        if key not in cache:
            cache[key] = inputs + len(gates)
            gates.append((2, key[0], key[1]))
        return cache[key]

    def build(var, vals):
        if not any(vals):
            return zero
        if all(vals):
            return one
        mid = len(vals) // 2
        low, high = build(var + 1, vals[:mid]), build(var + 1, vals[mid:])
        if low == high:
            return low
        return nand(nand(nand(var, var), low), nand(var, high))

    values = [table.get(x, 0) for x in range(1 << inputs)]
    wires = [build(0, [(v >> k) & 1 for v in values]) for k in reversed(range(outputs))]
    return Circuit(inputs, tuple(gates), tuple(wires))


def simulate(table, radius):
    tape = set()
    rows = []
    head = q = 0
    for _ in range(150):
        assert -radius <= head <= radius
        bits = sum(1 << (radius - pos) for pos in tape)
        rows.append((q, head + radius, bits))
        if q == len(table):
            return rows
        write, step, q = table[q][head in tape]
        tape.add(head) if write else tape.discard(head)
        head += step
    raise AssertionError("longer than fixture limit")


def diagram(table, radius, lengths, override=None, override_lengths=None):
    rows = simulate(table, radius)
    local = max(lengths)
    ju, su = width(len(lengths)), width(local)
    qbits, hbits, tape_bits = width(len(table)), width(2 * radius), 2 * radius + 1
    selection = {}
    pos = 0
    for j, ell in enumerate(lengths):
        for u in range(ell + 1):
            q, h, tape = rows[min(pos + u, len(rows) - 1)]
            selection[(j << su) | u] = (((q << hbits) + h) << tape_bits) + tape
        pos += ell
    if override is not None:
        for j, u, q, h, tape in override:
            selection[(j << su) | u] = (((q << hbits) + h) << tape_bits) + tape
    lens = dict(enumerate(lengths))
    lens.update(override_lengths or {})
    return Diagram(len(lengths), local, radius, lookup(ju, su, lens),
                   lookup(ju + su, qbits + hbits + tape_bits, selection))


def run():
    small = (((1, -1, 1), (1, -1, 1)), ((1, 1, 2), (1, 1, 2)))
    big = (((1, 1, 1), (1, -1, 1)), ((1, -1, 0), (0, -1, 2)),
           ((1, 1, 4), (1, -1, 3)), ((1, 1, 3), (0, 1, 0)))
    good = 0
    for table, radius, cuts in [(small, 2, [2]), (small, 2, [1, 1]),
                                (big, 20, [107]), (big, 20, [3, 17, 50, 3, 34]),
                                (big, 20, [1] * 107)]:
        obj = diagram(table, radius, cuts)
        code = obj.code()
        assert Diagram.parse(code, len(table) + 1) == obj
        assert check(table, code, 150) == sum(cuts)
        good += 1

    negative = {}
    def reject(name, witness, expected):
        try:
            check(small, witness, 10)
        except Invalid as error:
            if str(error) != expected:
                raise AssertionError((name, str(error), expected))
            negative[name] = expected
        else:
            raise AssertionError(name)

    one = diagram(small, 2, [2])
    two = diagram(small, 2, [1, 1])
    reject("zero_length", diagram(small, 2, [1,1], override_lengths={0:0}).code(), "invalid block length")
    reject("oversized_length", replace(one, local_bound=2,
           length=lookup(1, 2, {0:3})).code(), "invalid block length")
    for name, field, reason in [
            ("start_tape", (0,0,0,2,1), "not the literal blank start"),
            ("stutter_step", (0,1,0,2,0), "incorrect literal transition"),
            ("wrong_write", (0,1,1,1,0), "incorrect literal transition"),
            ("wrong_head", (0,1,1,2,4), "incorrect literal transition"),
            ("wrong_state", (0,1,0,1,4), "incorrect literal transition"),
            ("out_of_range_head", (0,1,1,7,4), "invalid physical configuration"),
            ("out_of_range_control", (0,1,3,1,4), "invalid physical configuration")]:
        reject(name, diagram(small, 2, [2], [field]).code(), reason)
    reject("uncharged_boundary_reset", diagram(small, 2, [1,1], [(1,0,0,2,0)]).code(), "unequal boundary rows")
    reject("early_halt", diagram(small, 2, [2,1]).code(), "halted before final endpoint")
    reject("live_endpoint", diagram(small, 2, [1]).code(), "final control is live")
    radius_zero = Diagram(1,1,0,lookup(1,1,{0:1}),lookup(2,4,{}))
    reject("outbound_move", radius_zero.code(), "move leaves represented interval")
    reject("trailing_garbage", one.code() << 1, "trailing bits")
    reject("missing_marker", 0, "missing marker")
    reject("unfunded_radius", int("1" + gamma(1) + gamma(1) + gamma(2049), 2), "unfunded radius")
    malformed = Circuit(one.length.inputs, ((2, 1, 0),), (0,0))
    reject("cyclic_gate", replace(one, length=malformed).code(), "forward or cyclic edge")
    malformed = Circuit(one.length.inputs, (), (5,0))
    reject("invalid_output", replace(one, length=malformed).code(), "unknown output wire")
    try:
        check(small, two.code(), 1)
    except WorkBudget:
        pass
    else:
        raise AssertionError("work budget silently changed semantics")
    return dict(status="PASS", valid_diagrams=good, physical_first_halts=[2,107],
                rejected_fixtures=negative, work_budget_distinguished=True,
                scope="Generic history codec and literal step tests only.")


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True))
