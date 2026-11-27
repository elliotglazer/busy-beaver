"""Structural refutation search for Goodstein-style equational PRA.

No PR function is evaluated. Each candidate is a finite, numerically coded proof.
This is an executable reference specification, NOT a literal binary TM yet.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
from time import perf_counter


def seq(xs):
    """Canonical integer code: sentinel 1, gamma(length+1), gamma(x+1)..."""
    def gamma(x):
        b = bin(x + 1)[2:]
        return '0' * (len(b) - 1) + b
    assert all(isinstance(x, int) and x >= 0 for x in xs)
    return int('1' + gamma(len(xs)) + ''.join(gamma(x) for x in xs), 2)


def unseq(n):
    if not isinstance(n, int) or n < 2:
        return None
    bits = bin(n)[3:]
    pos = 0
    def take():
        nonlocal pos
        start = pos
        while pos < len(bits) and bits[pos] == '0':
            pos += 1
        zeros = pos - start
        if pos + zeros >= len(bits):
            return None
        value = int(bits[pos:pos + zeros + 1], 2) - 1
        pos += zeros + 1
        return value
    size = take()
    if size is None or size > len(bits) - pos:
        return None
    out = []
    for _ in range(size):
        value = take()
        if value is None:
            return None
        out.append(value)
    return out if pos == len(bits) else None


Z = seq([0, 0])
S = seq([1])
def zero_fn(n): return seq([0, n])
def projection(n, i): return seq([2, n, i])
def compose(g, *fs): return seq([3, g, *fs])
def recurse(g, h): return seq([4, g, h])
def var(i): return seq([0, i])
def app(f, *args): return seq([1, f, *args])
ZERO = app(Z)
def succ(t): return app(S, t)
ONE = succ(ZERO)


class Syntax:
    def __init__(self):
        self.functions = {}
        self.terms = {}

    def arity(self, f):
        stack = [(f, False)]
        while stack:
            code, exit = stack.pop()
            if code in self.functions:
                continue
            parts = unseq(code)
            if not parts:
                self.functions[code] = None
                continue
            tag = parts[0]
            if tag == 0 and len(parts) == 2:
                self.functions[code] = parts[1]
            elif tag == 1 and len(parts) == 1:
                self.functions[code] = 1
            elif tag == 2 and len(parts) == 3:
                n, i = parts[1:]
                self.functions[code] = n if 0 <= i < n else None
            elif (tag == 3 and len(parts) >= 3) or (tag == 4 and len(parts) == 3):
                children = parts[1:]
                if any(child >= code for child in children):
                    self.functions[code] = None
                elif not exit:
                    stack.append((code, True))
                    stack.extend((child, False) for child in children)
                elif tag == 3:
                    g, *fs = children
                    m = self.functions[g]
                    n = self.functions[fs[0]]
                    self.functions[code] = n if m == len(fs) and n is not None and all(self.functions[h] == n for h in fs) else None
                else:
                    g, h = children
                    n = self.functions[g]
                    self.functions[code] = n + 1 if n is not None and self.functions[h] == n + 2 else None
            else:
                self.functions[code] = None
        return self.functions[f]

    def term(self, t):
        stack = [(t, False)]
        while stack:
            code, exit = stack.pop()
            if code in self.terms:
                continue
            parts = unseq(code)
            if parts and parts[0] == 0 and len(parts) == 2:
                self.terms[code] = True
            elif parts and parts[0] == 1 and len(parts) >= 2:
                f, *args = parts[1:]
                if f >= code or any(a >= code for a in args) or self.arity(f) != len(args):
                    self.terms[code] = False
                elif not exit:
                    stack.append((code, True))
                    stack.extend((a, False) for a in args)
                else:
                    self.terms[code] = all(self.terms[a] for a in args)
            else:
                self.terms[code] = False
        return self.terms[t]


def substitute(t, x, replacement):
    """Finite postorder substitution; inserted terms are not substituted again."""
    done = {}
    stack = [(t, False)]
    while stack:
        code, exit = stack.pop()
        if code in done:
            continue
        parts = unseq(code)
        if parts[0] == 0:
            done[code] = replacement if parts[1] == x else code
        elif not exit:
            stack.append((code, True))
            stack.extend((a, False) for a in parts[2:])
        else:
            done[code] = app(parts[1], *(done[a] for a in parts[2:]))
    return done[t]


def variables(t):
    out, seen, stack = set(), set(), [t]
    while stack:
        code = stack.pop()
        if code in seen:
            continue
        seen.add(code)
        parts = unseq(code)
        if parts[0] == 0:
            out.add(parts[1])
        else:
            stack.extend(parts[2:])
    return out


def unfold(t):
    parts = unseq(t)
    if parts[0] != 1:
        return None
    f, *args = parts[1:]
    definition = unseq(f)
    tag = definition[0]
    if tag == 0:
        return ZERO
    if tag == 2:
        return args[definition[2]]
    if tag == 3:
        g, *fs = definition[1:]
        return app(g, *(app(h, *args) for h in fs))
    if tag == 4:
        g, h = definition[1:]
        *params, last = args
        if last == ZERO:
            return app(g, *params)
        last_parts = unseq(last)
        if last_parts and len(last_parts) == 3 and last_parts[:2] == [1, S]:
            predecessor = last_parts[2]
            return app(h, *params, predecessor, app(f, *params, predecessor))
    return None


def check_steps(steps):
    syntax, proved = Syntax(), []
    for ins in steps:
        if not ins:
            return None
        tag, *data = ins
        def reference(i): return 0 <= i < len(proved)
        if tag == 0 and len(data) == 1 and syntax.term(data[0]):
            eq = (data[0], data[0])
        elif tag == 1 and len(data) == 1 and syntax.term(data[0]):
            rhs = unfold(data[0])
            if rhs is None:
                return None
            eq = (data[0], rhs)
        elif tag == 2 and len(data) == 1 and reference(data[0]):
            eq = tuple(reversed(proved[data[0]]))
        elif tag == 3 and len(data) == 2 and all(reference(i) for i in data):
            ab, bc = (proved[i] for i in data)
            if ab[1] != bc[0]: return None
            eq = (ab[0], bc[1])
        elif tag == 4 and len(data) == 3 and reference(data[0]) and syntax.term(data[2]):
            i, x, t = data
            eq = tuple(substitute(a, x, t) for a in proved[i])
        elif tag == 5 and len(data) == 3 and reference(data[0]) and syntax.term(data[2]):
            i, x, context = data
            eq = tuple(substitute(context, x, a) for a in proved[i])
        elif tag == 6 and len(data) == 8 and all(reference(i) for i in data[:3]):
            i, j, k, x, z, g, h, w = data
            if x == z or not all(syntax.term(t) for t in (g,h,w)):
                return None
            if z in variables(g) or z in variables(h):
                return None
            base = (substitute(g,x,ZERO), substitute(h,x,ZERO))
            step1 = (substitute(g,x,succ(var(x))), substitute(w,z,g))
            step2 = (substitute(w,z,h), substitute(h,x,succ(var(x))))
            if (proved[i],proved[j],proved[k]) != (base,step1,step2):
                return None
            eq = (g,h)
        else:
            return None
        proved.append(eq)
    return proved[-1] if proved else None


def check_code(n):
    coded = unseq(n)
    if coded is None:
        return None
    steps = [unseq(code) for code in coded]
    return check_steps(steps)


def refutation(n):
    return check_code(n) == (ZERO, ONE)


def search(limit=None):
    n = 0
    while limit is None or n < limit:
        if refutation(n):
            return n
        n += 1
    return None


def self_test():
    start = perf_counter()
    for xs in ([],[0],[1,2,3],[0,0,0],[2**100,7]):
        assert unseq(seq(xs)) == xs
    syntax=Syntax()
    add_g=projection(1,0)
    add_h=compose(S,projection(3,2))
    add=recurse(add_g,add_h)
    assert syntax.arity(add)==2
    assert syntax.arity(recurse(S,S)) is None
    x,z=var(0),var(1)
    g,h,w=app(add,ZERO,x),x,succ(z)
    recursive_step=app(add,ZERO,succ(x))
    h_call=unfold(recursive_step)
    projection_call=app(projection(3,2),ZERO,x,g)
    base_call=app(add,ZERO,ZERO)
    base_mid=unfold(base_call)
    steps=[
        [1,base_call],
        [1,base_mid],
        [3,0,1],
        [1,recursive_step],
        [1,h_call],
        [1,projection_call],
        [5,5,1,succ(z)],
        [3,3,4],
        [3,7,6],
        [0,succ(x)],
        [6,2,8,9,0,1,g,h,w],
        [4,10,0,ONE],
        [2,11],
        [3,11,12],
    ]
    assert check_steps(steps[:11]) == (g,h)
    assert check_steps(steps[:12]) == (app(add,ZERO,ONE),ONE)
    assert check_steps(steps)==(app(add,ZERO,ONE),app(add,ZERO,ONE))
    wrong=[row[:] for row in steps[:11]]
    wrong[-1][3]=0
    assert check_steps(wrong) is None
    wrong=[row[:] for row in steps[:11]]
    wrong[-1][5]=0
    assert check_steps(wrong) is None
    assert check_steps([[0,ZERO]]) != (ZERO,ONE)
    coded=seq([seq(row) for row in steps[:11]])
    assert check_code(coded)==(g,h)
    assert not refutation(coded)
    bounded=20000
    assert search(bounded) is None
    source=Path(__file__).read_bytes()
    return {'status':'PASS','rules':7,'positive_example':'Add(0,x)=x via uniqueness induction',
            'proof_steps':11,'encoded_proof_bits':coded.bit_length(),
            'max_term_bits':max(g,h,w,recursive_step,base_mid).bit_length(),
            'negative_controls':['wrong induction premise','nonfresh induction placeholder','reflexivity is not contradiction'],
            'bounded_search_codes':bounded,'seconds':perf_counter()-start,
            'sha256':hashlib.sha256(source).hexdigest(),
            'literal_binary_tm':False,'state_count':None}


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--self-test',action='store_true')
    parser.add_argument('--search',action='store_true')
    parser.add_argument('--search-limit',type=int)
    args=parser.parse_args()
    if args.self_test:
        result=self_test()
        Path(__file__).with_suffix('.test.json').write_text(json.dumps(result,indent=2)+'\n')
        print(json.dumps(result))
    elif args.search or args.search_limit is not None:
        n=search(args.search_limit)
        if n is not None:
            print('PRA refutation found; code bit length:',n.bit_length())
    else:
        parser.print_help()
