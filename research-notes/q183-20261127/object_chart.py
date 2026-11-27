"""Least Horn closure over the structural union of finite object-DAG fragments."""
from collections import defaultdict, deque
from itertools import product
from pathlib import Path
import sys

ARCHIVE = Path(__file__).resolve().parent.parent / "consistency-calculus-20261119" / "q" / "astra62"
sys.path.insert(0, str(ARCHIVE))
from horn import ARITY, RULES

TAGS = ("O", "L", "R", "Z", "V", "S", "A", "M", "F", "E", "I", "Q")
JUDGMENTS = {"Th", "Ne", "NT", "NF", "ST", "SF"}
BY_HEAD = defaultdict(list)
for index, (_, conclusion, premises) in enumerate(RULES):
    BY_HEAD[conclusion[0]].append((index, conclusion, premises))


def gamma(n):
    bits = bin(n + 1)[2:]
    return "0" * (len(bits) - 1) + bits


def encode_fragment(nodes):
    bits = "1"
    for i, (tag, *ids) in enumerate(nodes):
        if tag not in TAGS or len(ids) != ARITY[tag] or any(not 0 <= j < i for j in ids):
            raise ValueError("invalid node")
        bits += format(TAGS.index(tag), "04b") + "".join(gamma(j) for j in ids)
    return int(bits, 2)


def decode_fragment(word):
    if word < 1:
        return None
    bits = bin(word)[3:]
    nodes = []
    pos = 0
    while pos < len(bits):
        if pos + 4 > len(bits):
            return None
        idx = int(bits[pos:pos + 4], 2)
        pos += 4
        if idx >= len(TAGS):
            return None
        tag = TAGS[idx]
        ids = []
        for _ in range(ARITY[tag]):
            leading = bits.find("1", pos)
            if leading < 0:
                return None
            end = leading + 1 + leading - pos
            if end > len(bits):
                return None
            ref = int(bits[leading:end], 2) - 1
            if ref >= len(nodes):
                return None
            ids.append(ref)
            pos = end
        nodes.append((tag, *ids))
    return nodes


class Objects:
    def __init__(self):
        self.nodes = []
        self.ids = {}
        self.intern(("O",))
        self.intern(("F",))

    def intern(self, node):
        if node not in self.ids:
            self.ids[node] = len(self.nodes)
            self.nodes.append(node)
        return self.ids[node]

    def add_word(self, word):
        local = decode_fragment(word)
        if local is None:
            return None
        translated = []
        for tag, *children in local:
            translated.append(self.intern((tag, *(translated[j] for j in children))))
        return translated

    def match(self, pattern, target, env):
        if isinstance(pattern, str):
            return env.setdefault(pattern, target) == target
        tag, *children = self.nodes[target]
        return tag == pattern[0] and all(self.match(p, j, env) for p, j in zip(pattern[1:], children))

    def value(self, pattern, env):
        if isinstance(pattern, str):
            return env[pattern]
        return self.ids[(pattern[0], *(self.value(p, env) for p in pattern[1:]))]

    def instance(self, atom, env):
        return (atom[0], *(self.value(p, env) for p in atom[1:]))

    def match_atom(self, atom, fact, env):
        return (len(atom) == len(fact) and atom[0] == fact[0]
                and all(self.match(p, j, env) for p, j in zip(atom[1:], fact[1:])))


def variables(tree):
    if isinstance(tree, str):
        return {tree}
    return set().union(*(variables(t) for t in tree[1:]))


class Closure:
    def __init__(self, domain):
        self.domain = domain
        self.rows = []
        self.derived = {}
        self.rejected_aux = set()

    def append(self, rule, fact, refs):
        if fact not in self.derived:
            self.derived[fact] = len(self.rows)
            self.rows.append((rule, fact, tuple(refs)))
        return self.derived[fact]

    def local_rules(self, fact):
        for rule, atom, body in BY_HEAD[fact[0]]:
            env = {}
            if not self.domain.match_atom(atom, fact, env):
                continue
            try:
                premises = [self.domain.instance(p, env) for p in body]
            except KeyError:
                continue
            yield rule, premises

    def local(self, fact):
        assert fact[0] != "Th"
        plans = {}
        pending = [fact]
        rank = {"Ne": (0, 1), "NT": (1, 2), "NF": (2, 2), "ST": (2, 3), "SF": (3, 3)}

        def order(item):
            level, field = rank[item[0]]
            return level, item[field]

        while pending:
            current = pending.pop()
            if current in self.derived or current in self.rejected_aux or current in plans:
                continue
            plans[current] = list(self.local_rules(current))
            for _, premises in plans[current]:
                assert all(order(p) < order(current) for p in premises)
                pending.extend(premises)
        for current in sorted(plans, key=order):
            for rule, premises in plans[current]:
                if all(p in self.derived for p in premises):
                    self.append(rule, current, [self.derived[p] for p in premises])
                    break
            else:
                self.rejected_aux.add(current)
        return self.derived.get(fact)

    def run(self):
        domain = self.domain
        choices = range(len(domain.nodes))
        candidates = []
        for goal in choices:
            fact = ("Th", goal)
            for rule, atom, body in BY_HEAD["Th"]:
                bound = {}
                if not domain.match_atom(atom, fact, bound):
                    continue
                missing = sorted(set().union(*(variables(p) for p in body)) - set(bound))
                assert len(missing) <= 1
                for values in product(choices, repeat=len(missing)):
                    env = dict(bound, **dict(zip(missing, values)))
                    try:
                        premises = [domain.instance(p, env) for p in body]
                    except KeyError:
                        continue
                    if all(p[0] == "Th" or self.local(p) is not None for p in premises):
                        candidates.append((rule, fact, premises))
        pending = [sum(p[0] == "Th" for p in ps) for _, _, ps in candidates]
        uses = defaultdict(list)
        ready = deque(i for i, count in enumerate(pending) if not count)
        for i, (_, _, premises) in enumerate(candidates):
            for p in premises:
                if p[0] == "Th":
                    uses[p].append(i)
        while ready:
            i = ready.popleft()
            rule, fact, premises = candidates[i]
            if fact in self.derived:
                continue
            self.append(rule, fact, [self.derived[p] for p in premises])
            for j in uses[fact]:
                pending[j] -= 1
                if not pending[j]:
                    ready.append(j)
        return self

    def proof(self, fact):
        if fact not in self.derived:
            return None
        live = {self.derived[fact]}
        for i in reversed(range(self.derived[fact] + 1)):
            if i in live:
                live.update(self.rows[i][2])
        order = {j: k for k, j in enumerate(sorted(live))}
        return [(self.rows[i][0], self.rows[i][1], tuple(order[k] for k in self.rows[i][2]))
                for i in sorted(live)]


def check_proof(domain, rows, end):
    if not rows or rows[-1][1] != end:
        return False
    for i, (rule, fact, refs) in enumerate(rows):
        if not 0 <= rule < len(RULES) or any(not 0 <= r < i for r in refs):
            return False
        if not fact or fact[0] not in JUDGMENTS or any(not 0 <= j < len(domain.nodes) for j in fact[1:]):
            return False
        _, head, body = RULES[rule]
        if len(body) != len(refs):
            return False
        env = {}
        if not domain.match_atom(head, fact, env):
            return False
        if not all(domain.match_atom(p, rows[j][1], env) for p, j in zip(body, refs)):
            return False
    return True


def run_phase(m):
    """Run one complete finite dyadic phase, including all descriptor tests."""
    from horn_blank import reference
    if m < 2 or m & (m - 1):
        raise ValueError("a phase requires a power of two at least two")
    domain = Objects()
    for d in range(m):
        domain.add_word(reference(d, m))
    chart = Closure(domain).run()
    return chart, chart.proof(("Th", domain.ids[("F",)]))
