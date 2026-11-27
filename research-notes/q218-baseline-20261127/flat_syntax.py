"""Superseded normalized kernel. Use dominant_syntax.py for the viable design.

Normalization can break raw-operand numerical dominance. This is retained as
research history, not a drop-in native replacement, machine or completeness proof.

All natural inputs decode. Invalid words decode to truth. Constructors produce
canonical words, except code 0 for truth and code 1 for relation(0,0).
"""
from functools import lru_cache
import random

TOP = ('top',)
BOTTOM = ('rel', 0, 0)

def gamma(n):
    s = bin(n + 1)[2:]
    return '0' * (len(s) - 1) + s

def read_gamma(s, i):
    j = i
    while j < len(s) and s[j] == '0':
        j += 1
    if j >= len(s):
        raise ValueError('unfinished label')
    width = j - i + 1
    if j + width > len(s):
        raise ValueError('unfinished label body')
    return int(s[j:j + width], 2) - 1, j + width

def parse_at(s, i=0):
    if i + 3 > len(s):
        raise ValueError('unfinished node')
    tag, i = s[i:i + 3], i + 3
    if tag == '000':
        return TOP, i
    if tag == '001':
        return BOTTOM, i
    if tag == '010':
        a, i = parse_at(s, i)
        b, i = parse_at(s, i)
        return (TOP if a == TOP and b == TOP else ('imp', a, b)), i
    if tag == '011':
        a, i = read_gamma(s, i)
        b, i = parse_at(s, i)
        return ('all', a, b), i
    if tag in ('100', '101'):
        a, i = read_gamma(s, i)
        b, i = read_gamma(s, i)
        return ('rel' if tag == '100' else 'eq', a, b), i
    raise ValueError('reserved tag')

def wire(f):
    if f == TOP:
        return '000'
    if f == BOTTOM:
        return '001'
    op = f[0]
    if op == 'imp':
        if f[1] == TOP and f[2] == TOP:
            return '000'
        return '010' + wire(f[1]) + wire(f[2])
    if op == 'all':
        return '011' + gamma(f[1]) + wire(f[2])
    if op in ('rel', 'eq'):
        return ('100' if op == 'rel' else '101') + gamma(f[1]) + gamma(f[2])
    raise ValueError(op)

def encode(f):
    w = wire(f)
    if w == '000':
        return 0
    if w == '001':
        return 1
    return int('1' + w, 2)

@lru_cache(maxsize=100000)
def decode(c):
    if c < 0:
        raise ValueError('natural number required')
    if c == 0:
        return TOP
    if c == 1:
        return BOTTOM
    s = bin(c)[3:]
    try:
        f, i = parse_at(s)
        return f if i == len(s) else TOP
    except ValueError:
        return TOP

def imp(a, b):
    return encode(('imp', decode(a), decode(b)))

def all_(a, body):
    return encode(('all', a, decode(body)))

def rel(a, b):
    return encode(('rel', a, b))

def eq(a, b):
    return encode(('eq', a, b))

def labels(f):
    op = f[0]
    if op == 'top':
        return set()
    if op in ('rel', 'eq'):
        return {f[1], f[2]}
    if op == 'all':
        return {f[1]} | labels(f[2])
    return labels(f[1]) | labels(f[2])

def depth(f):
    if f[0] in ('top', 'rel', 'eq'):
        return 0
    if f[0] == 'all':
        return 1 + depth(f[2])
    return 1 + max(depth(f[1]), depth(f[2]))

def stack_decode(c):
    """Independent iterative parser with explicit pending constructor frames."""
    if c < 2:
        return TOP if c == 0 else BOTTOM
    s, i, frames = bin(c)[3:], 0, []
    try:
        while True:
            if i + 3 > len(s):
                return TOP
            tag, i = s[i:i + 3], i + 3
            if tag in ('010', '011'):
                if tag == '010':
                    frames.append(('left',))
                else:
                    a, i = read_gamma(s, i)
                    frames.append(('all', a))
                continue
            if tag == '000':
                f = TOP
            elif tag == '001':
                f = BOTTOM
            elif tag in ('100', '101'):
                a, i = read_gamma(s, i)
                b, i = read_gamma(s, i)
                f = ('rel' if tag == '100' else 'eq', a, b)
            else:
                return TOP
            while frames:
                frame = frames.pop()
                if frame[0] == 'all':
                    f = ('all', frame[1], f)
                elif frame[0] == 'left':
                    frames.append(('right', f))
                    break
                else:
                    a = frame[1]
                    f = TOP if a == TOP and f == TOP else ('imp', a, f)
            else:
                return f if i == len(s) else TOP
    except ValueError:
        return TOP

def selftest():
    counts = {'raw_codes': 0, 'constructors': 0, 'linear_depth': 0}
    for c in range(1 << 16):
        f = decode(c)
        assert f == stack_decode(c), c
        assert all(x < c for x in labels(f)), (c, f)
        assert decode(encode(f)) == f, (c, f)
        assert len(wire(f)) <= c.bit_length() + 3
        counts['raw_codes'] += 1
    rng = random.Random(218)
    pool = list(range(64))
    for _ in range(10000):
        a, b = rng.choice(pool), rng.choice(pool)
        i, u, r, e = imp(a, b), all_(a, b), rel(a, b), eq(a, b)
        af, bf = decode(a), decode(b)
        assert decode(i) == (TOP if af == TOP and bf == TOP else ('imp', af, bf))
        assert decode(u) == ('all', a, bf)
        assert decode(r) == ('rel', a, b)
        assert decode(e) == ('eq', a, b)
        assert i.bit_length() <= a.bit_length() + b.bit_length() + 10
        assert u.bit_length() <= b.bit_length() + 2 * (a + 1).bit_length() + 6
        assert max(r.bit_length(), e.bit_length()) <= 2 * (a + 1).bit_length() + 2 * (b + 1).bit_length() + 2
        assert r > a and r > b and e > a and e > b and r != e
        for c in (i, u, r, e):
            assert decode(c) == stack_decode(c)
            assert all(x < c for x in labels(decode(c)))
        if max(i.bit_length(), u.bit_length()) < 2048:
            pool.extend((i, u))
        if len(pool) > 300:
            pool = pool[-200:]
        counts['constructors'] += 4
    c = 0
    for n in range(1, 129):
        c = all_(0, c)
        assert depth(decode(c)) == n
        assert c.bit_length() == 4 * n + 4
        counts['linear_depth'] += 1
    return counts

if __name__ == '__main__':
    import json
    print(json.dumps({'status': 'pass', 'checks': selftest()}, indent=2))
