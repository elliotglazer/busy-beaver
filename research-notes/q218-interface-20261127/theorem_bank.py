"""Exact fixed-point reachability with an addressable bank of previously proved Horn theorems."""
from collections import deque
from delta_codec import encode
from live_interface import ARITY, EMPTY, RULES, TAGS, Objects, actions, check_proof, gamma_bits, step, terminal

START = EMPTY, ()


def validate_dictionary(d):
    if d.nodes[:2] != [("O",),("F",)]:
        raise ValueError("missing canonical O,F prefixes")
    canonical = {}
    for i,node in enumerate(d.nodes):
        if not isinstance(node,tuple) or not node or node[0] not in TAGS:
            raise ValueError("invalid dictionary object tag")
        if len(node) != ARITY[node[0]]+1:
            raise ValueError("invalid dictionary object arity")
        if any(type(c) is not int or not 0 <= c < i for c in node[1:]):
            raise ValueError("dictionary edge is not strictly backwards")
        if node in canonical:
            raise ValueError("duplicate dictionary object")
        canonical[node] = i
    if d.ids != canonical:
        raise ValueError("dictionary index disagrees with records")


def cost(state):
    base,marks = state
    return len(encode(base))+len(marks)+sum(gamma_bits(j) for j in marks if j >= 0)


def key(i, marks):
    return -2-marks[i] if i >= 0 and marks[i] >= 0 else i


def matches(pattern,fact,env,nodes,marks,global_nodes):
    if pattern[0] != fact[0] or len(pattern) != len(fact):
        return False
    pending = [(p,key(i,marks)) for p,i in zip(pattern[1:],fact[1:])]
    while pending:
        p,i = pending.pop()
        if i == -1:
            return False
        if isinstance(p,str):
            if env.setdefault(p,i) != i:
                return False
        else:
            if i < -1:
                tag,*children = global_nodes[-2-i]
                args = [-2-j for j in children]
            else:
                tag,*children = nodes[i]
                args = [key(j,marks) for j in children]
            if p[0] != tag:
                return False
            pending.extend(zip(p[1:],args))
    return True


def transition(d,known,state,op):
    base,marks = state
    nodes,facts = base
    cmd,*args = op
    if cmd == "import":
        j, = args
        if 0 <= j < len(d.nodes):
            tag = d.nodes[j][0]
            return (nodes+((tag,*([-1]*ARITY[tag])),),facts),marks+(j,)
    elif cmd == "mark":
        i, = args
        if 0 <= i < len(nodes) and marks[i] < 0:
            tag,*kids = nodes[i]
            if all(j >= 0 and marks[j] >= 0 for j in kids):
                j = d.ids.get((tag,*(marks[j] for j in kids)))
                if j is not None:
                    return base,marks[:i]+(j,)+marks[i+1:]
    elif cmd == "hyp":
        i, = args
        if 0 <= i < len(nodes) and marks[i] in known:
            return (nodes,facts+(("Th",i),)),marks
    elif cmd == "derive":
        rid,indices,refs = args
        if not (0 <= rid < len(RULES)) or any(i < 0 or i >= len(nodes) for i in indices):
            return None
        _,head,premises = RULES[rid]
        if len(refs) != len(premises) or any(i < 0 or i >= len(facts) for i in refs):
            return None
        f = (head[0],*indices)
        env = {}
        if matches(head,f,env,nodes,marks,d.nodes) and all(
                matches(p,facts[r],env,nodes,marks,d.nodes) for p,r in zip(premises,refs)):
            return (nodes,facts+(f,)),marks
    else:
        nxt = step(base,op)
        if nxt is not None:
            if cmd == "new":
                marks = marks+(-1,)
            if cmd == "drop_obj":
                i = args[0]
                marks = marks[:i]+marks[i+1:]
            return nxt,marks
    return None


def choices(d,state):
    base,marks = state
    yield from actions(base)
    for j in range(len(d.nodes)):
        yield "import",j
    for i in range(len(marks)):
        yield "mark",i
        yield "hyp",i


def outputs(state):
    base,marks = state
    for factno,(kind,*ids) in enumerate(base[1]):
        if kind == "Th":
            j = marks[ids[0]]
            if j >= 0:
                yield j,factno


def explore(d,known,cap):
    validate_dictionary(d)
    pred,queue = {},deque()
    if cost(START) <= cap:
        pred[START] = None
        queue.append(START)
    exported = {}
    def path(state):
        out = []
        while pred[state] is not None:
            state,op = pred[state]
            out.append(op)
        return out[::-1]
    while queue:
        state = queue.popleft()
        for j,r in outputs(state):
            if j not in known and j not in exported:
                exported[j] = path(state),r
        if terminal(state[0]):
            i = next(i for i,f in enumerate(state[0][1]) if f[0] == "Th" and state[0][0][f[1]][0] == "F")
            return exported,(path(state),i),len(pred)
        for op in choices(d,state):
            nxt = transition(d,known,state,op)
            if nxt is not None and cost(nxt) <= cap and nxt not in pred:
                pred[nxt] = state,op
                queue.append(nxt)
    return exported,None,len(pred)


def phases(d,cap):
    validate_dictionary(d)
    known,modules,set_sizes = set(),[],[]
    while True:
        more,success,count = explore(d,known,cap)
        set_sizes.append(count)
        if success:
            modules.append((None,*success))
            return True,modules,set_sizes
        if not more:
            return False,modules,set_sizes
        modules.extend((j,*receipt) for j,receipt in more.items())
        known.update(more)


def replay_modules(d,modules):
    validate_dictionary(d)
    # d is the read-only addressing dictionary; fresh mixed objects go only to ground.
    ground = Objects()
    for j,node in enumerate(d.nodes):
        if ground.intern(node) != j:
            raise ValueError("noncanonical addressing dictionary")
    bank,proof = {},[]
    for export,path,factno in modules:
        state,live,facts = START,[],[]
        for op in path:
            nxt = transition(d,bank,state,op)
            if nxt is None:
                raise ValueError(("invalid module operation",op))
            cmd,*args = op
            if cmd == "import":
                live.append(args[0])
            elif cmd == "new":
                tag,*ix = args
                live.append(ground.intern((tag,*(live[i] for i in ix))))
            elif cmd == "drop_obj":
                live.pop(args[0])
            elif cmd == "drop_fact":
                facts.pop(args[0])
            elif cmd == "mark":
                i = args[0]
                assert live[i] == nxt[1][i]
            elif cmd == "hyp":
                facts.append(bank[live[args[0]]])
            else:
                rid,ix,rr = args
                f = (RULES[rid][1][0],*(live[i] for i in ix))
                premises = tuple(facts[i] for i in rr)
                proof.append((rid,f,premises))
                facts.append(len(proof)-1)
            state = nxt
        if not 0 <= factno < len(facts):
            raise ValueError("invalid export fact")
        p = facts[factno]
        target = ground.ids[("F",)] if export is None else export
        if state[0][1][factno][0] != "Th" or proof[p][1] != ("Th",target):
            raise ValueError("export mismatch")
        if export is not None:
            if (export,factno) not in outputs(state) or export in bank:
                raise ValueError("unmarked or duplicate export")
            bank[export] = p
        else:
            # Emit a proof ending in the designated False row even if discovered as an earlier fact.
            proof = proof[:p+1]
            break
    if proof and not check_proof(ground,proof,proof[-1][1]):
        raise AssertionError("ordinary 49-clause replay")
    return ground,proof,bank
