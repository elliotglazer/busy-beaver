"""Additive Cantor-list CADJ model and explicit power-position spine certificates.
This is a finite executable check, not an ordinary-Q proof bank.
"""
from __future__ import annotations
import hashlib
import json
from math import isqrt
from pathlib import Path
from random import Random

def pair(a: int, b: int) -> int:
    s = a + b
    return s * (s + 1) // 2 + b

def unpair(n: int) -> tuple[int, int]:
    s = (isqrt(8 * n + 1) - 1) // 2
    b = n - s * (s + 1) // 2
    return s - b, b

def node(x: int) -> tuple[int, int, int, int] | None:
    if x < 2:
        return None
    h, tail = unpair(x // 2 - 1)
    return x & 1, h // 2, h & 1, tail

def node_equation(x: int, c: int, key: int, bit: int, tail: int) -> bool:
    s = 2 * key + bit + tail
    return c in (0, 1) and bit in (0, 1) and x == s * (s + 1) + 2 * tail + 2 + c

def cons(key: int, bit: int, tail: int, color: int) -> int:
    assert bit in (0, 1) and color in (0, 1)
    s = tail + 2 * key + bit
    return s * (s + 1) + 2 * tail + 2 + color

def lookup(x: int, key: int) -> int:
    while x >= 2:
        _, k, b, x = node(x)
        if k == key:
            return b
    return 0

def rho(x: int, u: int) -> int:
    return (x & 1) ^ (u & 1) ^ lookup(x, u)

def adj(x: int, y: int) -> int:
    return cons(y, (x & 1) ^ (y & 1), x, 1 - (x & 1))

def pow2(v: int) -> bool:
    return v > 0 and v & (v - 1) == 0

def next_power(v: int) -> int:
    return 1 << v.bit_length()

def record(v: int) -> tuple[int, int]:
    b = next_power(v)
    return b - 1 + 2 * b * v, 2 * b * b

def digit(w: int, a: int, d: int) -> int:
    return w // a % d

def bit1(w: int, a: int) -> bool:
    return w // a % 2 == 1

def trace(x: int) -> tuple[int, int, int]:
    """Return (W, boundary mask M, top marker U), root record in low bits."""
    chain = [x]
    while chain[-1] >= 2:
        chain.append(node(chain[-1])[-1])
    W, M, U = 1, 0, 1
    for v in reversed(chain):
        r, d = record(v)
        W, M, U = r + d * W, 1 + d * M, d * U
    return W, M, U

def read_record(w: int, a: int, U: int) -> tuple[int, int] | None:
    """Parse low unary width at power-position a; return(value,factor)."""
    q = w // a
    b = 1
    while q & b:
        b *= 2
        if a * (2 * b * b) > U:
            return None
    d = 2 * b * b
    if a * d > U:
        return None
    r = q % d
    v = r // (2 * b)
    if b != next_power(v) or r + 1 != b + 2 * b * v:
        return None
    return v, d

def verify_trace(x: int, W: int, M: int, U: int) -> bool:
    H = 2 * (x + 1) ** 8
    if not (0 <= W <= H and 0 <= M <= H and 0 <= U <= H):
        return False
    if not (pow2(U) and U <= W < 2 * U and M < U and bit1(M, 1)):
        return False
    root = read_record(W, 1, U)
    if root is None or root[0] != x:
        return False
    a = 1
    while a < U:
        if bit1(M, a):
            rec = read_record(W, a, U)
            if rec is None:
                return False
            v, d = rec
            if v > x or digit(M, a, d) != 1:
                return False
            nxt = a * d
            if v < 2:
                if nxt != U:
                    return False
            else:
                if not (nxt < U and bit1(M, nxt)):
                    return False
                nrec = read_record(W, nxt, U)
                if nrec is None:
                    return False
                c, key, b, tail = node(v)
                if nrec[0] != tail or not node_equation(v, c, key, b, tail):
                    return False
        a *= 2
    return True

def lookup_from_trace(x: int, u: int, W: int, M: int, U: int) -> int:
    assert verify_trace(x, W, M, U)
    a = 1
    while a < U:
        if bit1(M, a):
            v, _ = read_record(W, a, U)
            if v >= 2:
                _, key, b, _ = node(v)
                if key == u:
                    return b
        a *= 2
    return 0

def run_checks() -> dict:
    count = {"unpair": 0, "node": 0, "diagonal": 0,
             "cons": 0, "cadj": 0, "trace": 0, "trace_lookup": 0,
             "numeric_bound": 0, "corruption_rejections": 0}
    max_ratio = 0.0
    for n in range(65536):
        a, b = unpair(n)
        assert pair(a, b) == n
        count["unpair"] += 1
    for x in range(4096):
        if x >= 2:
            c, k, b, t = node(x)
            assert node_equation(x, c, k, b, t)
            assert t < x and k < x and (t + 1) ** 2 <= x
            count["node"] += 1
        assert rho(x, x) == 0
        count["diagonal"] += 1
        W, M, U = trace(x)
        assert verify_trace(x, W, M, U)
        assert W <= 2 * (x + 1) ** 8
        assert U.bit_length() - 1 <= 8 * max(1, x.bit_length())
        count["trace"] += 1
        count["numeric_bound"] += 1
        max_ratio = max(max_ratio, (U.bit_length()-1) / max(1, x.bit_length()))
        for u in (0, 1, x, x + 1):
            assert lookup_from_trace(x, u, W, M, U) == lookup(x, u)
            count["trace_lookup"] += 1
        # Missing root marker, wrong top marker, bit-flipped root, and extra boundary.
        bad = [(W, M ^ 1, U), (W, M, U * 2), (W ^ 1, M, U)]
        r, d = record(x)
        if d > 2:
            bad.append((W, M | 2, U))
        for w, m, top in bad:
            assert not verify_trace(x, w, m, top)
            count["corruption_rejections"] += 1
    for x in range(64):
        for y in range(64):
            z = adj(x, y)
            c, k, b, t = node(z)
            assert (c, k, b, t) == (1-(x&1), y, (x&1)^(y&1), x)
            count["cons"] += 1
            for u in list(range(64)) + [x, y, z, z+1]:
                assert rho(z, u) == int(not rho(x, u) or u == y)
                count["cadj"] += 1
    rng = Random(27112026)
    for i in range(256):
        bits = 1 + (i * 17) % 2048
        x, y, u = (rng.getrandbits(bits) for _ in range(3))
        z = adj(x, y)
        for v in (u, x, y, z):
            assert rho(z, v) == int(not rho(x, v) or v == y)
            count["cadj"] += 1
        W, M, U = trace(x)
        assert verify_trace(x, W, M, U)
        assert W <= 2 * (x + 1) ** 8
        count["trace"] += 1
        count["numeric_bound"] += 1
    return {"status": "passed", "counts": count,
            "max_small_trace_bits_per_input_bit": max_ratio,
            "limits": "finite executable checks; no ordinary arithmetic proof bank or TM"}
    
if __name__ == "__main__":
    result = run_checks()
    result["source_sha256"] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    out = Path(__file__).with_name("cantor-cadj-model-checks.json")
    out.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result))
