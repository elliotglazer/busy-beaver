"""Raw-child flat native syntax. Supersedes the normalized constructors.

Pair is injective, not onto. Malformed raw codes denote truth. Constructors
preserve every raw operand. No TM or consistency theorem is claimed here.
"""
from functools import lru_cache

def bits(n):
    return '' if n == 0 else bin(n)[2:]

def gamma(n):
    w = bin(n + 1)[2:]
    return '0' * (len(w) - 1) + w

def pair(a, b):
    if a < 0 or b < 0:
        raise ValueError('natural operands required')
    if a == b == 0:
        return 0
    return int('1' + gamma(a.bit_length()) + bits(a) + bits(b), 2)

def unpair(p):
    if p == 0:
        return 0, 0
    s = bin(p)[3:]
    z = 0
    while z < len(s) and s[z] == '0':
        z += 1
    if z >= len(s) or 2*z + 1 > len(s):
        return None
    k = int(s[z:2*z+1], 2) - 1
    i = 2*z + 1
    if i + k > len(s):
        return None
    aw, bw = s[i:i+k], s[i+k:]
    if aw and aw[0] != '1' or bw and bw[0] != '1':
        return None
    a, b = int(aw, 2) if aw else 0, int(bw, 2) if bw else 0
    return None if a == b == 0 else (a, b)

def unpair_arithmetic(p):
    """Independent decoder using bit masks and shifts rather than substrings."""
    if p == 0:
        return 0, 0
    length = p.bit_length() - 1
    tail = p - (1 << length)
    if tail == 0:
        return None
    z = length - tail.bit_length()
    used = 2*z + 1
    if used > length:
        return None
    k = ((tail >> (length - used)) & ((1 << (z+1)) - 1)) - 1
    remaining = length - used
    if k > remaining:
        return None
    b_length = remaining - k
    a = (tail >> b_length) & ((1 << k) - 1)
    b = tail & ((1 << b_length) - 1)
    if a.bit_length() != k or b.bit_length() != b_length or a == b == 0:
        return None
    return a, b

def imp(a, b):
    return 4*pair(a, b)

def rel(a, b):
    return 4*pair(a, b)+1

def all_(label, body):
    return 4*pair(body, label)+2

def eq(a, b):
    return 4*pair(a, b)+3

@lru_cache(maxsize=100000)
def decode(c):
    if c == 0:
        return ('top',)
    ab = unpair(c // 4)
    if ab is None:
        return ('top',)
    a, b = ab
    tag = c % 4
    if tag == 0:
        return 'imp', decode(a), decode(b)
    if tag == 1:
        return 'rel', a, b
    if tag == 2:
        return 'all', b, decode(a)
    return 'eq', a, b

def labels(a):
    if a[0] == 'top':
        return set()
    if a[0] in ('rel', 'eq'):
        return {a[1], a[2]}
    if a[0] == 'all':
        return {a[1]} | labels(a[2])
    return labels(a[1]) | labels(a[2])

def depth(a):
    if a[0] == 'all':
        return 1 + depth(a[2])
    if a[0] == 'imp':
        return 1 + max(depth(a[1]), depth(a[2]))
    return 0

def check():
    seen = set()
    report = {'raw_pair_decodes': 0, 'pair_instances': 0,
              'constructor_instances': 0, 'raw_freshness': 0, 'depths': []}
    for p in range(65536):
        assert unpair(p) == unpair_arithmetic(p), p
        report['raw_pair_decodes'] += 1
    for a in range(256):
        for b in range(256):
            p = pair(a, b)
            assert unpair(p) == (a, b)
            assert unpair_arithmetic(p) == (a, b)
            assert p not in seen and p >= a and p >= b
            seen.add(p)
            report['pair_instances'] += 1
            bound = a.bit_length() + b.bit_length() + 2*(a.bit_length()+1).bit_length()+2
            for tag in range(4):
                c = 4*p+tag
                assert c >= a and c >= b and c.bit_length() <= bound
                report['constructor_instances'] += 1
            assert rel(a,b) != eq(a,b)
            assert rel(a,b) > a and rel(a,b) > b
            assert eq(a,b) > a and eq(a,b) > b
    for c in range(65536):
        assert all(a < c for a in labels(decode(c))), c
        report['raw_freshness'] += 1
    assert imp(0,0) == 0 and rel(0,0) == 1
    c = 0
    for k in range(1,129):
        c = all_(0,c)
        assert depth(decode(c)) == k
        assert c.bit_length() <= 8*k*k
        if k in (1,2,4,8,16,32,64,128):
            report['depths'].append({'depth': k, 'bits': c.bit_length()})
    return {'status': 'pass', 'checks': report}

if __name__ == '__main__':
    import json
    print(json.dumps(check(), indent=2))
