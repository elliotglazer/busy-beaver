"""Finite controls for the tower and weak-zero Boolean identities."""
from itertools import product
from hashlib import sha256
import json

def check_trace(n, h, code):
    if min(n, h, code) < 0 or code.bit_length() > (h + 1) * (n + 1):
        return False
    mask = (1 << (h + 1)) - 1
    digits = [(code >> ((h + 1) * i)) & mask for i in range(n + 1)]
    if digits[0] != 1 or digits[-1] != h or any(v > h for v in digits):
        return False
    return all(y == 1 << x for x, y in zip(digits, digits[1:]))

tests = []
digits = [1]
for n in range(5):
    h = digits[-1]
    c = sum(x << (i * (h + 1)) for i, x in enumerate(digits))
    assert check_trace(n, h, c)
    assert not check_trace(n, h, c ^ 1)
    assert not check_trace(n, h, c | 1 << ((n + 1) * (h + 1)))
    tests.append([n, h, c.bit_length()])
    if n < 4:
        digits.append(1 << h)
rows = 0
for antecedent, eq_before, eq_after in product(range(2), repeat=3):
    if eq_before > eq_after:
        continue
    f = max(antecedent - eq_before, 0)
    g = max(antecedent - eq_after, 0)
    assert g + max(f - g, 0) == f
    rows += 1
print(json.dumps(dict(traces=tests, malformed_rejected=2*len(tests), qh_boolean_rows=rows)))

