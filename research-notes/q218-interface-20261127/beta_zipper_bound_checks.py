"""Bounded recurrence and interpolation checks for actual binary-table prefixes."""
from fractions import Fraction
from math import comb, factorial, gcd, lcm
import json
import random


def code(q, left, right, states):
    diagonal = left + right
    return q + states * (diagonal * (diagonal + 1) // 2 + right)


def advance(left, right, write, move):
    if move == 1:
        return 2 * left + write, right // 2
    return left // 2, 4 * (right // 2) + 2 * write + left % 2


def width(left, right):
    return left.bit_length() + max(0, right.bit_length() - 1)


def evaluation(poly, x):
    result = 0
    for coefficient in reversed(poly):
        result = result * x + coefficient
    return result


def interpolation(values):
    r = len(values)
    out = [0] * r
    for j, value in enumerate(values, 1):
        p = [value * (-1) ** (r - j) * comb(r - 1, j - 1) * j ** (r - 1)]
        for index in range(1, r + 1):
            if index != j:
                p = [a + index * b for a, b in zip(p + [0], [0] + p)]
        out = [a + b for a, b in zip(out, p)]
    while out and out[-1] == 0:
        out.pop()
    return out


def checks():
    cells = 0
    crossings = 0
    for left in range(64):
        for right in range(64):
            old = width(left, right)
            for write in (0, 1):
                for move in (-1, 1):
                    next_left, next_right = advance(left, right, write, move)
                    new = width(next_left, next_right)
                    assert new <= old + 1
                    if new > old:
                        assert max(next_left, next_right) >= 2 ** old
                        assert 2 * code(0, next_left, next_right, 4) >= 4 * (4 ** old)
                        crossings += 1
                    cells += 1
    packed = 0
    for w in range(11):
        rows = set()
        for left in range(2 ** w):
            span_left = left.bit_length()
            for right in range(2 ** (w + 1 - span_left)):
                assert width(left, right) <= w
                out = (span_left, left + 2 ** span_left * right)
                assert out not in rows and out[1] < 2 ** (w + 1)
                rows.add(out)
                packed += 1
    rng = random.Random(20261127)
    interpolants = 0
    congruences = 0
    rejected_integers = 0
    crt_witnesses = 0
    for fixture in range(72):
        controls = 5
        table = {(q, read): (rng.randrange(2), rng.choice((-1, 1)), rng.randrange(controls))
                 for q in range(controls - 1) for read in (0, 1)}
        q = left = right = 0
        values = []
        for _ in range(18):
            values.append(code(q, left, right, controls))
            if q == controls - 1:
                break
            write, move, q = table[q, right % 2]
            left, right = advance(left, right, write, move)
        for r in range(2, min(len(values), 8) + 1):
            poly = interpolation(values[:r])
            h = factorial(r - 1)
            for j, actual in enumerate(values[:r], 1):
                assert evaluation(poly, Fraction(-1, j)) == h * actual
            interpolants += 1
            if len(poly) > 1:
                lead = abs(poly[-1])
                k = next(k for k in range(1, 4 * lead.bit_length() + 12) if lead % k)
                assert k > r
                assert (evaluation(poly, Fraction(-1, k)) / h).denominator != 1
                rejected_integers += 1
            c = factorial(r) * (max(values[:r]) + 1)
            b, product = 0, 1
            for j, actual in enumerate(values[:r], 1):
                m = 1 + j * c
                assert gcd(product, m) == 1
                b += product * (((actual - b) * pow(product, -1, m)) % m)
                product *= m
            residual = h * b - evaluation(poly, c)
            assert product > r * c ** r
            for j, actual in enumerate(values[:r], 1):
                assert b % (1 + j*c) == actual and residual % (1 + j*c) == 0
                congruences += 1
            if r == len(values) and q == controls - 1:
                crt_witnesses += 1
    progression = 0
    geometry_bounds = 0
    for c in range(1, 257):
        for r in range(1, 14):
            moduli = [1 + k * c for k in range(1, r + 1)]
            assert lcm(*moduli) >= r * c ** r
            progression += 1
        h = c.bit_length()
        w = h + (h + 1).bit_length() + 8
        for controls in (2, 3, 5, 17):
            n = controls * (w + 1) * 2 ** (w + 1)
            assert controls * 4 ** w // 2 > 1 + (2*n + 1)*c
            geometry_bounds += 1
    return dict(status="PASS", individual_moves=cells, span_crossings=crossings,
                packed_configurations=packed, actual_table_fixtures=72,
                interpolants=interpolants, nonintegrality_checks=rejected_integers,
                checked_congruences=congruences, full_first_halt_crt_witnesses=crt_witnesses,
                progression_bounds=progression, geometric_thresholds=geometry_bounds)


if __name__ == "__main__":
    print(json.dumps(checks(), sort_keys=True))
