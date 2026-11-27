"""Exact finite live-interface search and fresh-occurrence replay for the 49 Horn rules."""
from collections import deque
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "q183-20261127"))
from object_chart import ARITY, RULES, TAGS, Objects, check_proof

EMPTY = ((), ())


def gamma_bits(index):
    return 2 * (index + 1).bit_length() - 1


def bits(state):
    objects, facts = state
    total = gamma_bits(len(objects)) + gamma_bits(len(facts))
    for _, *children in objects:
        total += 4 + sum(1 if j < 0 else 1 + gamma_bits(j) for j in children)
    for _, *args in facts:
        total += 3 + sum(gamma_bits(j) for j in args)
    return total


def match_atom(objects, pattern, fact, env):
    if pattern[0] != fact[0] or len(pattern) != len(fact):
        return False
    pending = list(zip(pattern[1:], fact[1:]))
    while pending:
        p, j = pending.pop()
        if not 0 <= j < len(objects):
            return False
        if isinstance(p, str):
            if env.setdefault(p, j) != j:
                return False
        else:
            node = objects[j]
            if node[0] != p[0]:
                return False
            pending.extend(zip(p[1:], node[1:]))
    return True


def step(state, action):
    objects, facts = state
    kind, *args = action
    if kind == "new":
        tag, *ids = args
        if tag in TAGS and len(ids) == ARITY[tag] and all(0 <= i < len(objects) for i in ids):
            return objects + ((tag, *ids),), facts
    elif kind == "drop_fact":
        i, = args
        if 0 <= i < len(facts):
            return objects, facts[:i] + facts[i + 1:]
    elif kind == "drop_obj":
        i, = args
        if 0 <= i < len(objects) and all(i not in f[1:] for f in facts):
            def rename(j):
                return -1 if j == i else j - (j > i)
            def record(row):
                return (row[0], *(rename(j) for j in row[1:]))
            return (tuple(record(r) for k, r in enumerate(objects) if k != i),
                    tuple(record(r) for r in facts))
    elif kind == "derive":
        rid, ids, refs = args
        if not 0 <= rid < len(RULES):
            return None
        _, head, body = RULES[rid]
        if len(refs) != len(body) or any(not 0 <= r < len(facts) for r in refs):
            return None
        fact = (head[0], *ids)
        env = {}
        if match_atom(objects, head, fact, env) and all(
                match_atom(objects, p, facts[r], env) for p, r in zip(body, refs)):
            return objects, facts + (fact,)
    return None


def actions(state):
    objects, facts = state
    inds = range(len(objects))
    for tag in TAGS:
        for args in product(inds, repeat=ARITY[tag]):
            yield ("new", tag, *args)
    for i in inds:
        yield ("drop_obj", i)
    for i in range(len(facts)):
        yield ("drop_fact", i)
    for rid, (_, head, body) in enumerate(RULES):
        matches = [[i for i, row in enumerate(facts) if row[0] == pat[0]] for pat in body]
        for refs in product(*matches):
            for args in product(inds, repeat=ARITY[head[0]]):
                yield ("derive", rid, args, refs)


def terminal(state):
    objects, facts = state
    return any(f[0] == "Th" and objects[f[1]][0] == "F" for f in facts)


def search(cap, goal=terminal):
    """Full deterministic BFS on the bit-capped graph. No unbounded proof heap in the state."""
    if cap < bits(EMPTY):
        return None, 0
    parent = {EMPTY: None}
    queue = deque([EMPTY])
    while queue:
        state = queue.popleft()
        if goal(state):
            path = []
            while parent[state] is not None:
                state, action = parent[state]
                path.append(action)
            return path[::-1], len(parent)
        for action in actions(state):
            target = step(state, action)
            if target is not None and bits(target) <= cap and target not in parent:
                parent[target] = state, action
                queue.append(target)
    return None, len(parent)


def replay(path):
    """Rebuild one path's complete fresh occurrence DAG and proof independently of hidden data."""
    state, heap, rows, live, old = EMPTY, [], [], [], []
    for action in path:
        target = step(state, action)
        if target is None:
            raise ValueError("invalid abstract step")
        kind, *args = action
        if kind == "new":
            tag, *ids = args
            heap.append((tag, *(live[i] for i in ids)))
            live.append(len(heap) - 1)
        elif kind == "drop_obj":
            live.pop(args[0])
        elif kind == "drop_fact":
            old.pop(args[0])
        else:
            rid, ids, refs = args
            fact = (RULES[rid][1][0], *(live[i] for i in ids))
            rows.append((rid, fact, tuple(old[r] for r in refs)))
            old.append(len(rows) - 1)
        state = target
    canonical, ids = Objects(), []
    for tag, *children in heap:
        ids.append(canonical.intern((tag, *(ids[j] for j in children))))
    proof = [(rid, (fact[0], *(ids[j] for j in fact[1:])), refs) for rid, fact, refs in rows]
    if proof and not check_proof(canonical, proof, proof[-1][1]):
        raise AssertionError("ground clause replay")
    return canonical, proof, state
