"""A lossless finite-interface wire with relative references for nearby packet endpoints."""
from collections import deque
from live_interface import EMPTY, ARITY, TAGS, actions, step, terminal

JS = ("Th", "Ne", "NT", "NF", "ST", "SF")


def gamma(n):
    value = bin(n + 1)[2:]
    return "0" * (len(value) - 1) + value


def adjacent(n):
    return 2 * n if n >= 0 else -2 * n - 1


def encode(state):
    objects, facts = state
    out = [gamma(len(objects)), gamma(len(facts))]
    for i, (tag, *children) in enumerate(objects):
        out.append(format(TAGS.index(tag), "04b"))
        for j in children:
            if j < 0:
                out.append("0")
            else:
                options = ("10" + gamma(j), "11" + gamma(i-j-1))
                out.append(min(options, key=len))
    previous = 3
    for kind, *args in facts:
        out.append(format(JS.index(kind), "03b"))
        for j in args:
            if j < 4:
                out.append("0" + format(j,"02b"))
            else:
                options = ("10" + gamma(j), "11" + gamma(adjacent(j-previous)))
                out.append(min(options, key=len))
                previous = j
    return "".join(out)


def decode(wire):
    cursor = 0
    def take(n):
        nonlocal cursor
        if cursor+n > len(wire):
            raise ValueError("truncated")
        result = wire[cursor:cursor+n]
        cursor += n
        return result
    def read_gamma():
        k = 0
        while take(1) == "0":
            k += 1
        return int("1"+take(k), 2)-1
    count, rows = read_gamma(), read_gamma()
    if count + rows > len(wire):
        raise ValueError("count exceeds wire")
    objects, facts = [], []
    for i in range(count):
        tagid = int(take(4),2)
        if tagid >= len(TAGS):
            raise ValueError("tag")
        tag = TAGS[tagid]
        children = []
        for _ in range(ARITY[tag]):
            if take(1) == "0":
                children.append(-1)
            else:
                relative = take(1) == "1"
                code = read_gamma()
                j = i-code-1 if relative else code
                if not 0 <= j < i:
                    raise ValueError("child")
                children.append(j)
        objects.append((tag, *children))
    previous = 3
    for _ in range(rows):
        jtag = int(take(3),2)
        if jtag >= len(JS):
            raise ValueError("judgment")
        kind = JS[jtag]
        args = []
        for _ in range(ARITY[kind]):
            if take(1) == "0":
                j = int(take(2),2)
            else:
                relative = take(1) == "1"
                code = read_gamma()
                delta = -(code//2)-1 if code % 2 else code//2
                j = previous + delta if relative else code
                if j < 4:
                    raise ValueError("noncanonical large reference")
                previous = j
            if j >= count:
                raise ValueError("argument")
            args.append(j)
        facts.append((kind, *args))
    if cursor != len(wire):
        raise ValueError("trailing data")
    return tuple(objects), tuple(facts)


def search_delta(cap, goal=terminal):
    """Same exact transitions and replay. Only retention under a wire-size cap changes."""
    if len(encode(EMPTY)) > cap:
        return None, 0
    pred, queue = {EMPTY: None}, deque([EMPTY])
    while queue:
        state = queue.popleft()
        if goal(state):
            path = []
            while pred[state] is not None:
                state, action = pred[state]
                path.append(action)
            return path[::-1], len(pred)
        for op in actions(state):
            nxt = step(state, op)
            if nxt is not None and nxt not in pred and len(encode(nxt)) <= cap:
                pred[nxt] = state, op
                queue.append(nxt)
    return None, len(pred)
