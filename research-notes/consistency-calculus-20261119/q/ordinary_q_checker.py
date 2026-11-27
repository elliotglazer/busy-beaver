"""Ordinary Q / exact Con_G proof checker, independent iterative implementation.

The public check_code default requires a refutation. Prefix mode checks actual
theorems for diagnostics. No resource exhaustion is converted to logical rejection.
The language, framing and rule IDs match the pinned 2026-11-13 H_Q convention.
This is a reference verifier, not an allocated two-symbol Turing machine.
"""
from dataclasses import dataclass


class Invalid(ValueError):
    pass


# These constructors are conveniences for fixtures, not trusted proof rules.
F = ('f',)
Z = ('z',)
def Var(i): return ('v', i)
def Succ(t): return ('s', t)
def Add(t, u): return ('+', t, u)
def Mul(t, u): return ('*', t, u)
def Eq(t, u): return ('e', t, u)
def Imp(a, b): return ('i', a, b)
def All(x, a): return ('q', x, a)
def Not(a): return Imp(a, F)
def Exists(x, a): return Not(All(x, Not(a)))
def close(labels, a):
    for x in reversed(labels):
        a = All(x, a)
    return a


x, y, z, u = (Var(i) for i in range(4))
EQ_AXIOMS = (
    close([0], Eq(x, x)),
    close([0, 1], Imp(Eq(x, y), Eq(y, x))),
    close([0, 1, 2], Imp(Eq(x, y), Imp(Eq(y, z), Eq(x, z)))),
    close([0, 1], Imp(Eq(x, y), Eq(Succ(x), Succ(y)))),
    close([0, 1, 2, 3], Imp(Eq(x, z), Imp(Eq(y, u), Eq(Add(x, y), Add(z, u))))),
    close([0, 1, 2, 3], Imp(Eq(x, z), Imp(Eq(y, u), Eq(Mul(x, y), Mul(z, u))))),
)
Q_AXIOMS = (
    close([0], Not(Eq(Succ(x), Z))),
    close([0, 1], Imp(Eq(Succ(x), Succ(y)), Eq(x, y))),
    close([0], Eq(Add(x, Z), x)),
    close([0, 1], Eq(Add(x, Succ(y)), Succ(Add(x, y)))),
    close([0], Eq(Mul(x, Z), Z)),
    close([0, 1], Eq(Mul(x, Succ(y)), Add(Mul(x, y), x))),
    close([0], Imp(Not(Eq(x, Z)), Exists(1, Eq(Succ(y), x)))),
)
RULE_NAMES = ('K', 'S', 'Peirce', 'EF', 'UI', 'QK', 'V', 'EQ', 'Q', 'MP', 'GEN')


def tokens(tree):
    """Serialize a fixture AST iteratively; terms/formulas have typed tags."""
    out, stack = [], [tree]
    for_term = {'v': 0, 'z': 1, 's': 2, '+': 3, '*': 4}
    for_formula = {'f': 0, 'e': 1, 'i': 2, 'q': 3}
    while stack:
        a = stack.pop()
        tag = a[0]
        out.append((for_term if tag in for_term else for_formula)[tag])
        if tag in ('v', 'q'):
            out.append(a[1])
        if tag in ('s',): stack.append(a[1])
        elif tag == 'q': stack.append(a[2])
        elif tag in ('+', '*', 'e', 'i'):
            stack.extend((a[2], a[1]))
    return out


def proof_fields(rows):
    out = [len(rows)]
    for rule, formula, ann in rows:
        ft = tokens(formula)
        body = [rule, len(ft)] + ft + [len(ann)] + list(ann)
        out.extend([len(body)] + body)
    return out


def gamma(k):
    if type(k) is not int or k < 1:
        raise Invalid('gamma requires a positive integer')
    b = bin(k)[2:]
    return '0' * (len(b) - 1) + b


def encode_fields(xs):
    if any(type(x) is not int or x < 0 for x in xs):
        raise Invalid('non-natural field')
    return int('1' + gamma(len(xs) + 1) + ''.join(gamma(x + 1) for x in xs), 2)


def decode_fields(code):
    if type(code) is not int or code < 1:
        raise Invalid('invalid G code')
    bits, pos = bin(code)[2:], 1
    def take_gamma():
        nonlocal pos
        zeros = 0
        while pos < len(bits) and bits[pos] == '0':
            pos += 1
            zeros += 1
        if pos + zeros >= len(bits):
            raise Invalid('truncated gamma block')
        val = int(bits[pos:pos + zeros + 1], 2)
        pos += zeros + 1
        return val
    count = take_gamma() - 1
    if count > len(bits) - pos:
        raise Invalid('field count exceeds remaining bits')
    xs = [take_gamma() - 1 for _ in range(count)]
    if pos != len(bits):
        raise Invalid('trailing G bits')
    return xs


@dataclass(frozen=True)
class Node:
    kind: str
    tag: str
    start: int
    end: int
    children: tuple
    label: int | None


class Arena:
    """Nodes point into one flat field stream; children receive smaller IDs."""
    def __init__(self, xs):
        self.xs, self.nodes = xs, []

    def parse(self, start, end, kind):
        pos, expected, frames = start, kind, []
        while True:
            begin = pos
            if pos >= end:
                raise Invalid('missing syntax child')
            tagnum = self.xs[pos]
            pos += 1
            if expected == 't':
                specs = {0: ('v', (), True), 1: ('z', (), False),
                         2: ('s', ('t',), False), 3: ('+', ('t', 't'), False),
                         4: ('*', ('t', 't'), False)}
            else:
                specs = {0: ('f', (), False), 1: ('e', ('t', 't'), False),
                         2: ('i', ('f', 'f'), False), 3: ('q', ('f',), True)}
            if tagnum not in specs:
                raise Invalid('typed syntax tag')
            tag, childkinds, has_label = specs[tagnum]
            label = None
            if has_label:
                if pos >= end:
                    raise Invalid('missing variable label')
                label = self.xs[pos]
                pos += 1
            frame = [expected, tag, begin, childkinds, [], label]
            if childkinds:
                frames.append(frame)
                expected = childkinds[0]
                continue
            while True:
                node_id = len(self.nodes)
                self.nodes.append(Node(frame[0], frame[1], frame[2], pos,
                                       tuple(frame[4]), frame[5]))
                if not frames:
                    if pos != end:
                        raise Invalid('unconsumed syntax fields')
                    return node_id
                parent = frames[-1]
                parent[4].append(node_id)
                if len(parent[4]) < len(parent[3]):
                    expected = parent[3][len(parent[4])]
                    break
                frame = frames.pop()

    def same(self, a, b):
        a, b = self.nodes[a], self.nodes[b]
        if a.kind != b.kind or a.end - a.start != b.end - b.start:
            return False
        return all(self.xs[a.start + j] == self.xs[b.start + j]
                   for j in range(a.end - a.start))

    def same_tokens(self, a, ts):
        a = self.nodes[a]
        return a.end - a.start == len(ts) and all(
            self.xs[a.start + j] == value for j, value in enumerate(ts))

    def free_in(self, root, label):
        stack = [root]
        while stack:
            a = self.nodes[stack.pop()]
            if a.tag == 'v' and a.label == label:
                return True
            if a.tag != 'q' or a.label != label:
                stack.extend(a.children)
        return False

    def term_labels(self, root):
        labels, stack = set(), [root]
        while stack:
            a = self.nodes[stack.pop()]
            if a.tag == 'v': labels.add(a.label)
            stack.extend(a.children)
        return labels

    def substitution(self, source, label, term, target):
        """Literal substitution comparison, with capture rejected; no expansion."""
        term_labels, stack = self.term_labels(term), [(source, target)]
        while stack:
            si, ti = stack.pop()
            s, t = self.nodes[si], self.nodes[ti]
            if s.kind != t.kind:
                return False
            if s.tag == 'v':
                if not self.same(term if s.label == label else si, ti):
                    return False
                continue
            if s.tag != t.tag:
                return False
            if s.tag == 'q':
                if s.label != t.label:
                    return False
                if s.label == label:
                    if not self.same(si, ti): return False
                    continue
                if s.label in term_labels and self.free_in(s.children[0], label):
                    return False
            stack.extend(zip(s.children, t.children))
        return True

    def schema(self, root, pattern):
        env, stack = {}, [(root, pattern)]
        while stack:
            node_id, p = stack.pop()
            if isinstance(p, str):
                if p in env and not self.same(env[p], node_id): return False
                env[p] = node_id
                continue
            a = self.nodes[node_id]
            if a.tag != p[0] or len(a.children) != len(p) - 1:
                return False
            stack.extend(zip(a.children, p[1:]))
        return True


SCHEMAS = (
    Imp('A', Imp('B', 'A')),
    Imp(Imp('A', Imp('B', 'C')), Imp(Imp('A', 'B'), Imp('A', 'C'))),
    Imp(Imp(Imp('A', 'B'), 'A'), 'A'),
    Imp(F, 'A'),
)
EQ_TOKENS = tuple(tokens(a) for a in EQ_AXIOMS)
Q_TOKENS = tuple(tokens(a) for a in Q_AXIOMS)


def check_fields(xs, *, require_refutation=True):
    if any(type(v) is not int or v < 0 for v in xs):
        raise Invalid('non-natural field')
    if not xs or not 1 <= xs[0] <= len(xs) - 1:
        raise Invalid('row count')
    arena, pos, previous, rules = Arena(xs), 1, [], []
    def take(end):
        nonlocal pos
        if pos >= end: raise Invalid('truncated record')
        value = xs[pos]
        pos += 1
        return value
    for row_index in range(xs[0]):
        size = take(len(xs))
        end = pos + size
        if end > len(xs): raise Invalid('record exceeds input')
        rule = take(end)
        size = take(end)
        formula_end = pos + size
        if formula_end > end: raise Invalid('formula exceeds record')
        root = arena.parse(pos, formula_end, 'f')
        pos = formula_end
        ann_size = take(end)
        ann_start = pos
        if pos + ann_size != end: raise Invalid('annotation framing')
        ann = xs[pos:end]
        pos = end
        a = arena.nodes[root]
        valid = False
        if 0 <= rule <= 3:
            valid = not ann and arena.schema(root, SCHEMAS[rule])
        elif rule == 4:
            if not ann or ann[0] != len(ann) - 1:
                raise Invalid('UI term framing')
            term = arena.parse(ann_start + 1, end, 't')
            if a.tag == 'i':
                left, right = a.children
                binder = arena.nodes[left]
                if binder.tag == 'q':
                    valid = arena.substitution(binder.children[0], binder.label, term, right)
        elif rule == 5 and not ann and a.tag == 'i':
            left, right = (arena.nodes[c] for c in a.children)
            if left.tag == 'q' and right.tag == 'i':
                body = arena.nodes[left.children[0]]
                qa, qb = (arena.nodes[c] for c in right.children)
                valid = (body.tag == 'i' and qa.tag == qb.tag == 'q'
                         and left.label == qa.label == qb.label
                         and arena.same(body.children[0], qa.children[0])
                         and arena.same(body.children[1], qb.children[0]))
        elif rule == 6 and not ann and a.tag == 'i':
            body, quantified = a.children
            qa = arena.nodes[quantified]
            valid = (qa.tag == 'q' and arena.same(body, qa.children[0])
                     and not arena.free_in(body, qa.label))
        elif rule in (7, 8):
            axioms = EQ_TOKENS if rule == 7 else Q_TOKENS
            valid = len(ann) == 1 and ann[0] < len(axioms) and arena.same_tokens(root, axioms[ann[0]])
        elif rule == 9 and len(ann) == 2 and all(k < row_index for k in ann):
            major = arena.nodes[previous[ann[0]]]
            valid = (major.tag == 'i' and arena.same(major.children[0], previous[ann[1]])
                     and arena.same(major.children[1], root))
        elif rule == 10 and len(ann) == 2 and ann[0] < row_index:
            valid = (a.tag == 'q' and a.label == ann[1]
                     and arena.same(a.children[0], previous[ann[0]]))
        if not valid:
            raise Invalid(f'invalid row {row_index} ({rule})')
        previous.append(root)
        rules.append(rule)
    if pos != len(xs): raise Invalid('trailing proof fields')
    is_refutation = arena.nodes[previous[-1]].tag == 'f'
    if require_refutation and not is_refutation:
        raise Invalid('last formula is not False')
    return {'rows': len(previous), 'rules': rules, 'nodes': len(arena.nodes),
            'refutation': is_refutation, 'last_tokens': xs[arena.nodes[previous[-1]].start:arena.nodes[previous[-1]].end]}


def check_code(code, *, require_refutation=True):
    return check_fields(decode_fields(code), require_refutation=require_refutation)
