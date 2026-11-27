"""Seed the finite local theorem bank with the archived full chart over its named DAG."""
from theorem_bank import START, Objects, RULES, check_proof, explore, transition, validate_dictionary
from object_chart import Closure


def compute_seed(d):
    validate_dictionary(d)
    chart = Closure(d).run()
    if chart.rows and not check_proof(d,chart.rows,chart.rows[-1][1]):
        raise AssertionError("invalid seed proof")
    return chart,{f[1]:i for f,i in chart.derived.items() if f[0] == "Th"}


def seeded_phase(d,cap):
    chart,initial = compute_seed(d)
    false = d.ids[("F",)]
    known,modules,counts = set(initial),[],[]
    if false in known:
        return chart,True,modules,counts
    while True:
        new,success,count = explore(d,known,cap)
        counts.append(count)
        if success:
            modules.append((None,*success))
            return chart,True,modules,counts
        if not new:
            return chart,False,modules,counts
        modules.extend((j,*path) for j,path in new.items())
        known.update(new)


def replay_seeded(d,chart,modules):
    validate_dictionary(d)
    if chart.domain is not d:
        raise ValueError("dictionary mismatch")
    ground = Objects()
    for i,node in enumerate(d.nodes):
        if ground.intern(node) != i:
            raise ValueError("noncanonical dictionary")
    rows = list(chart.rows)
    if rows and not check_proof(ground,rows,rows[-1][1]):
        raise ValueError("invalid chart")
    bank = {f[1]:i for i,(_,f,_) in enumerate(rows) if f[0] == "Th"}
    false = ground.ids[("F",)]
    if false in bank:
        return ground,rows[:bank[false]+1],bank
    for name,path,exit_fact in modules:
        state,objects,facts = START,[],[]
        for action in path:
            nxt = transition(d,bank,state,action)
            if nxt is None:
                raise ValueError(action)
            cmd,*args = action
            if cmd == "import":
                objects.append(args[0])
            elif cmd == "new":
                tag,*ids = args
                objects.append(ground.intern((tag,*(objects[j] for j in ids))))
            elif cmd == "drop_obj":
                objects.pop(args[0])
            elif cmd == "drop_fact":
                facts.pop(args[0])
            elif cmd == "mark":
                if objects[args[0]] != nxt[1][args[0]]:
                    raise AssertionError("incorrect mark")
            elif cmd == "hyp":
                facts.append(bank[objects[args[0]]])
            elif cmd == "derive":
                rid,ix,rr = args
                fact = RULES[rid][1][0],*(objects[i] for i in ix)
                rows.append((rid,fact,tuple(facts[r] for r in rr)))
                facts.append(len(rows)-1)
            else:
                raise ValueError(action)
            state = nxt
        if not 0 <= exit_fact < len(facts):
            raise ValueError("exit fact")
        i = facts[exit_fact]
        fact = state[0][1][exit_fact]
        if fact[0] != "Th" or rows[i][1] != ("Th",false if name is None else name):
            raise ValueError("exit mismatch")
        if name is None:
            rows = rows[:i+1]
            break
        if state[1][fact[1]] != name or name in bank:
            raise ValueError("uncertified export")
        bank[name] = i
    if rows and not check_proof(ground,rows,rows[-1][1]):
        raise AssertionError("original-rule replay")
    return ground,rows,bank
