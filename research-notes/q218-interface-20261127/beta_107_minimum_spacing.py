"""Determine the least beta spacing for one literal 107-step blank-tape run."""
from math import gcd, prod
import json

TABLE = (
    ((1, 1, 1), (1, -1, 1)),
    ((1, -1, 0), (0, -1, 2)),
    ((1, 1, 4), (1, -1, 3)),
    ((1, 1, 3), (0, 1, 0)),
)


def actual_codes():
    tape = set()
    head = q = 0
    codes = []
    for _ in range(150):
        left = sum(1 << (head - 1 - pos) for pos in tape if pos < head)
        right = sum(1 << (pos - head) for pos in tape if pos >= head)
        diag = left + right
        codes.append(q + 5 * (diag * (diag + 1) // 2 + right))
        if q == 4:
            assert len(codes) == 108 and len(tape) == 13
            return codes
        write, move, q = TABLE[q][head in tape]
        if write:
            tape.add(head)
        else:
            tape.discard(head)
        head += move
    raise AssertionError("no first halt within the fixture cap")


def solve():
    values = actual_codes()
    n = len(values)
    primes = [p for p in range(2, n) if all(p % d for d in range(2, int(p**0.5) + 1))]
    allowed = {}
    for p in primes:
        residues = {0}
        for s in range(1, p):
            vals = {a % p for j, a in enumerate(values, 1) if (1 + j*s) % p == 0}
            if len(vals) <= 1:
                residues.add(s)
        allowed[p] = residues
    forced = [p for p in primes if allowed[p] == {0}]
    d = prod(forced)
    assert forced == [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
    first = next(k for k in range(1, 2000) if all(k*d % p in s for p, s in allowed.items()))
    c = first * d
    assert first == 520 and c == 16946362408138823259600
    x = 0
    modulus = 1
    for j, actual in enumerate(values, 1):
        m = 1 + j*c
        g = gcd(modulus, m)
        difference = actual - x
        assert 0 <= actual < m and difference % g == 0
        reduced = m // g
        correction = (difference // g * pow(modulus // g, -1, reduced)) % reduced
        x += modulus * correction
        modulus *= reduced
        assert 0 <= x < modulus
    assert all(x % (1 + j*c) == a for j, a in enumerate(values, 1))
    assert values[:2] == [0, 6]
    return dict(status="PASS", states=4, table=TABLE, duration=107, final_set_bits=13,
                forced_primes=forced, primorial=str(d), first_spacing_multiplier=first,
                least_spacing=str(c), spacing_bits=c.bit_length(),
                least_numerator_at_least_spacing_bits=x.bit_length(),
                combined_modulus_bits=modulus.bit_length(), numerator_hex=hex(x)[2:],
                scope="Minimum spacing is global; numerator is minimized at this spacing.")


if __name__ == "__main__":
    print(json.dumps(solve(), sort_keys=True))
