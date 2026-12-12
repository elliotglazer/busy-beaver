"""Check the raw Counting readback deduction directly from 169 source PCs.

Run with source.sites.json as the sole argument. This supplemental check
uses the inherited postfix macro contracts. It does not import the packet
generator, certify the controller, or formalize the chart interpretation.
"""
from hashlib import sha256
import json
from pathlib import Path
import sys


def require(test, note):
    if not test:
        raise ValueError(note)


def pair(x, y, offset=0):
    if isinstance(x, int) and isinstance(y, int):
        return (x + y) * (x + y + 1) + 2 * y + offset
    return (offset, x, y)


def plus(x):
    if isinstance(x, int):
        return x + 1
    n, a, b = x
    return pair(a, b, n + 1)


def app(x, y):
    return pair(x, y, 1)


# Formula equality and term application intentionally have the same raw code.
eq = app


def detach(antecedent, implication):
    marker, x, y = implication
    require(marker == 0 and x == antecedent, "detachment mismatch")
    return y


def eval_row(tokens, a, b, c):
    values = {"A": c, "B": a, "C": b, "Z": 0}
    stack = []
    for t in tokens:
        if t == "*":
            y, x = stack.pop(), stack.pop()
            stack.append(pair(x, y))
        elif t == "+":
            stack.append(plus(stack.pop()))
        else:
            stack.append(values[t])
    require(len(stack) == 1, "row effect")
    return stack[0]


def main(path):
    data = Path(path).read_bytes()
    digest = sha256(data).hexdigest()
    require(digest == "3996f21bd7b1d3fd7dda2285e1e0d7603ba245b3237ba86990be620b3f93a7ab", "source digest")
    source = [(op, r) for _, op, r in json.loads(data)]
    # Here we identify macro words by opcode and operand only. The release
    # source checker additionally verifies their full control-flow graphs.
    templates = {"Z": source[296:310], "*": source[701:721], "+": [("CI", 5)]}
    for pc, reg, tag in ((32, 0, "A"), (51, 6, "B"), (198, 4, "C")):
        templates[tag] = source[pc:pc+19]
        require(templates[tag] == templates["Z"] + [
            ("CD", reg), ("CI", 3), ("IC3", 5), ("CD", 3), ("IC2", reg)
        ], "register copy")

    def read(start, end):
        pc, word = start, ""
        while pc < end:
            length, t = max((len(m), t) for t, m in templates.items()
                            if source[pc:pc+len(m)] == m)
            word += t
            pc += length
        require(pc == end, "partial macro")
        return word

    zero, k, euclidean, guard, head = (read(lo, hi) for lo, hi in (
        (296, 310), (310, 450), (450, 667), (667, 912), (912, 929)))
    a, b, c, x = "a", "b", "c", "x"
    T = 0
    F = app(T, T)
    require(eval_row(zero, a, b, c) == 0, "zero")
    require(eval_row(head, a, b, c) == app(F, T) == 3, "abstraction head")
    require(eval_row(k, a, b, c) == eq(app(pair(b, b, 2), a), b), "K")
    require(eval_row(euclidean, a, b, c) == pair(eq(a, b), pair(eq(a, c), eq(c, b))), "Euclid")
    require(eval_row(guard, a, b, c) == pair(eq(app(F, a), b), eq(app(app(F, b), T), b)), "guard")

    # x is an arbitrary raw term, not a sample numeral. Only constant
    # subexpressions are folded. Every detachment uses literal raw syntax.
    d = app(F, x)
    u = app(pair(d, d, 2), T)
    proof = eval_row(k, T, d, 0)
    require(proof == eq(u, d), "K instance")
    line = detach(proof, eval_row(euclidean, u, d, d))
    reflexivity = detach(proof, line)
    require(reflexivity == eq(d, d), "reflexivity")
    result = detach(reflexivity, eval_row(guard, x, d, 0))
    require(result == eq(app(app(F, app(F, x)), T), app(F, x)), "readback")
    print(json.dumps(dict(source_sha256=digest, k=k, euclidean=euclidean,
                          guard=guard, abstraction_prefix=head, detachments=3,
                          readback="(F(Fx))T=Fx")))


if __name__ == "__main__":
    main(sys.argv[1])
