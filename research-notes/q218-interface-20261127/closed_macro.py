"""An admissible closed-term macro. Every accepted path expands to original 49-clause rows."""
from collections import deque
from delta_codec import encode
from live_interface import EMPTY, RULES, Objects, actions, check_proof, step, terminal

IDS = {n:i for i,(n,_,_) in enumerate(RULES)}
START = EMPTY, ()


def cost(state):
    base, flags = state
    return len(encode(base)) + len(flags)


def closed_step(state, action):
    base, flags = state
    objs, facts = base
    if action[0] == "nt_closed":
        _, x, t = action
        if not (0 <= x < len(objs) and 0 <= t < len(objs) and flags[t]):
            return None
        return (objs, facts + (("NT",x,t),)), flags
    target = step(base,action)
    if target is None:
        return None
    if action[0] == "new":
        _, tag, *children = action
        flag = tag == "Z" or (tag in {"S","A","M"} and all(flags[i] for i in children))
        flags = flags + (flag,)
    elif action[0] == "drop_obj":
        i = action[1]
        flags = flags[:i]+flags[i+1:]
    return target, flags


def search_closed(cap, goal=terminal):
    if cost(START) > cap:
        return None, 0
    q, prior = deque([START]), {START:None}
    while q:
        state = q.popleft()
        base, flags = state
        if goal(base):
            path = []
            while prior[state] is not None:
                state, act = prior[state]
                path.append(act)
            return path[::-1],len(prior)
        def choices():
            yield from actions(base)
            for x in range(len(flags)):
                for t in range(len(flags)):
                    if flags[t]:
                        yield "nt_closed",x,t
        for act in choices():
            nxt = closed_step(state,act)
            if nxt is not None and nxt not in prior and cost(nxt) <= cap:
                prior[nxt] = state,act
                q.append(nxt)
    return None,len(prior)


def expand(path):
    state, heap, rows, live, facts = START, [], [], [], []
    nt_rows = {}
    def nt(x,t):
        stack = [(t,False)]
        while stack:
            j, done = stack.pop()
            if (x,j) in nt_rows:
                continue
            tag,*kids = heap[j]
            if tag not in ("Z","S","A","M"):
                raise AssertionError("closed flag disagrees with occurrence")
            if not done:
                stack.append((j,True))
                stack.extend((c,False) for c in kids)
            else:
                refs = tuple(nt_rows[x,c] for c in kids)
                nt_rows[x,j] = len(rows)
                rows.append((IDS["nt-"+tag],("NT",x,j),refs))
        return nt_rows[x,t]
    for action in path:
        target = closed_step(state,action)
        if target is None:
            raise ValueError("invalid macro step")
        k,*args = action
        if k == "new":
            tag,*kids = args
            heap.append((tag,*(live[j] for j in kids)))
            live.append(len(heap)-1)
        elif k == "drop_obj":
            live.pop(args[0])
        elif k == "drop_fact":
            facts.pop(args[0])
        elif k == "nt_closed":
            x,t = args
            facts.append(nt(live[x],live[t]))
        else:
            rid,js,refs = args
            rows.append((rid,(RULES[rid][1][0],*(live[j] for j in js)),tuple(facts[j] for j in refs)))
            facts.append(len(rows)-1)
        state = target
    d, mapping = Objects(), []
    for tag,*kids in heap:
        mapping.append(d.intern((tag,*(mapping[j] for j in kids))))
    ground = [(rid,(f[0],*(mapping[i] for i in f[1:])),refs) for rid,f,refs in rows]
    if ground and not check_proof(d,ground,ground[-1][1]):
        raise AssertionError("49-rule expansion invalid")
    return d,ground,state
