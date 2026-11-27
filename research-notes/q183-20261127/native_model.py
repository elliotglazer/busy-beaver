"""Finite checks of the all-natural CADJ model and the native depth bound."""
from functools import lru_cache
from math import isqrt


@lru_cache(maxsize=None)
def fields(number):
    payload = bin(number)[3:] if number else ""
    if not payload:
        return 0, "", ()
    color = int(payload[0])
    wire = payload[1:]
    entries = []
    pos = 0
    while pos < len(wire):
        stop = wire.find("0", pos)
        if stop < 0:
            return color, "", ()
        width = stop - pos
        start = stop + 1
        end = start + width
        if end >= len(wire):
            return color, "", ()
        key_bits = wire[start:end]
        key = int(key_bits or "0", 2)
        if key.bit_length() != width:
            return color, "", ()
        entries.append((key, int(wire[end])))
        pos = end + 1
    return color, wire, tuple(entries)


def relation(x, u):
    color, _, entries = fields(x)
    bit = next((bit for key, bit in entries if key == u), 0)
    return color ^ fields(u)[0] ^ bit


def complement(x, y):
    color, wire, _ = fields(x)
    key = bin(y)[2:] if y else ""
    entry = "1" * len(key) + "0" + key + str(color ^ fields(y)[0])
    return int("1" + str(1 - color) + entry + wire, 2)


@lru_cache(maxsize=None)
def depth(n):
    if n in (0, 1) or n % 4 in (1, 3):
        return 0
    pair = n // 4
    diagonal = (isqrt(8 * pair + 1) - 1) // 2
    b = pair - diagonal * (diagonal + 1) // 2
    a = diagonal - b
    children = (a,) if n % 4 == 2 else (a, b)
    assert all(not c or 2 * c.bit_length() <= n.bit_length() for c in children)
    return 1 + max(map(depth, children))


def check():
    probes = list(range(32))
    pairs = [(x, y) for x in probes for y in probes]
    pairs += [(complement(x, y), y) for x, y in pairs]
    cases = 0
    for x, y in pairs:
        z = complement(x, y)
        assert relation(x, x) == relation(z, z) == 0
        assert z.bit_length() <= x.bit_length() + 2 * y.bit_length() + 5
        assert all(key < z for key, _ in fields(z)[2])
        for u in [*probes, x, y, z]:
            assert relation(z, u) == (not relation(x, u) or u == y)
            cases += 1
    for n in range(65536):
        assert depth(n) <= 1 + n.bit_length().bit_length()
    print(f"{len(pairs)} complement pairs, {cases} CADJ tuples, 65536 native depth checks")


if __name__ == "__main__":
    check()
