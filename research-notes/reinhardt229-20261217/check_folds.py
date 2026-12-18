"""Independent fold and launch replay for the 229-state table. Python 3.10+.

Run python -B check_folds.py PATH-TO/reinhardt-287-336-milestones
Add --emit-cnf NEWFILE to write the optional SAT instance.
Input tables use zero-based state numbers. Only the standard library is used.
"""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Enable Python assertions")
here = Path(__file__).resolve().parent

def digest(data):
    return sha256(data).hexdigest()

def parse(raw):
    def arm(s):
        if s == "---":
            return None
        assert s[0] in "01" and s[1] in "LR" and s[2:].isdigit()
        return int(s[0]), s[1], int(s[2:])
    table = [[arm(s) for s in row.split()] for row in raw.decode("ascii").splitlines()]
    assert all(len(r) == 2 for r in table)
    return table

def encode(t, tnf=False):
    names = "ABCDEFGHIJKLMNOPQRSTUVWXYabcdefghijklmnopqrstuvwxyz"
    def arm(tr):
        if not tr:
            return "0RZ" if tnf else "---"
        w, d, q = tr
        v = (names[q] if q < len(names) else f"[{q}]") if tnf else str(q)
        return str(w) + d + v
    a, b = ("", "_") if tnf else (" ", "\n")
    return (b.join(a.join(map(arm, row)) for row in t) + "\n").encode("ascii")

def reachable(t, start=0):
    seen = {start}
    todo = [start]
    for q in todo:
        for tr in t[q]:
            if tr and tr[2] not in seen:
                seen.add(tr[2])
                todo.append(tr[2])
    return seen

def compact(t, keep, redirect=None):
    idx = {q:i for i,q in enumerate(sorted(keep))}
    redirect = redirect or {}
    def fix(tr):
        if tr:
            w,d,q = tr
            return w,d,idx[redirect.get(q,q)]
    return [[fix(tr) for tr in t[q]] for q in idx]

def unfold(src, plan):
    raw = (src / "nodc" / "reinhardt_nodc_con.tbl").read_bytes()
    assert digest(raw) == "4d5370f9c5a24fa9f8c56e74c3ec33dd0cfbecad335c9d3bb1ac02c9d8d5173a"
    t = parse(raw)
    assert len(t) == 287 and plan["foldMode"] == "bypass85"
    t[85][0] = (1,"R",79)
    # This layout uses command dispatch with no separate elementarity command.
    t[275][1] = (1,"L",238)
    pos = {int(k):v for k,v in plan["reuse"].items()}
    def arm(k, b):
        if k == 52:
            return (0,"L",10) if b else (1,"R",79)
        return b,"L",pos[k]
    for k,(l,r) in enumerate(plan["pairs"],300):
        assert l < k and r < k
        row = [arm(r,0),arm(l,1)]
        pos[k] = len(t)
        t.append(row)
    root, = plan["roots"]
    t[234][0] = arm(root,0)
    t = compact(t,reachable(t))
    assert len(t) == 240
    assert digest(encode(t)) == "db12f231b64ad89d5ab26a08e58ad36a0956a3b317064a200eafb84658abadc2"
    return t

def candidates(t):
    # An arriving transition leaves its written bit in the cell on the right.
    inbound = [set() for _ in t]
    for row in t:
        for bit,tr in enumerate(row):
            if tr:
                inbound[tr[2]].add((bit,*tr[:2]))
    sides = [[q for q in range(45,len(t)) if inbound[q] == {(s,s,"L")}] for s in (0,1)]
    routers = [h for h,r in enumerate(t)
               if all(tr and tr[:2] == (b,"L") for b,tr in enumerate(r))]
    opts = {}
    for a,b in product(*sides):
        routes = []
        for d in (0,1):
            if t[a][d] == t[b][d]:
                routes.append([None])
            else:
                routes.append([h for h in routers
                               if t[t[h][0][2]][d] == t[a][d] and t[t[h][1][2]][d] == t[b][d]])
        for hs in product(*routes):
            reserve = set()
            for h in hs:
                if h is not None:
                    reserve.update((h,t[h][0][2],t[h][1][2]))
            if not reserve.intersection((a,b)):
                opts[a,b,hs] = reserve
    return opts

def sat_check(opts, selected):
    # Variables 1..n select legal folds. Variable p(i,j) certifies at least
    # j selections among the first i. Only the necessary implications are needed.
    keys = list(opts)
    n = len(keys)
    assert n == 19 and len(selected) == 9 and set(selected) <= opts.keys()
    truth = {i for i,k in enumerate(keys,1) if k in selected}
    assert len(truth) == 9
    clauses = []
    for i,j in combinations(range(1,n+1),2):
        x,y = keys[i-1],keys[j-1]
        a,b = set(x[:2]),set(y[:2])
        if a & b or a & opts[y] or b & opts[x]:
            clauses.append([-i,-j])
    conflicts = len(clauses)
    def p(i,j):
        return n + 9*(i-1) + j
    for i in range(1,n+1):
        for j in range(1,10):
            v = p(i,j)
            if sum(x in truth for x in range(1,i+1)) >= j:
                truth.add(v)
            if i < j:
                clauses.append([-v])
                continue
            # If the first i-1 positions do not suffice, choose i and
            # require at least j-1 in the preceding prefix.
            base = [-v] + ([p(i-1,j)] if i > 1 else [])
            clauses.append(base + [i])
            if j > 1:
                clauses.append(base + [p(i-1,j-1)])
    clauses.append([p(n,9)])
    assert all(any((abs(x) in truth) == (x > 0) for x in row) for row in clauses)
    comments = [f"c {i} {a} {b} {h0} {h1}" for i,(a,b,(h0,h1)) in enumerate(keys,1)]
    dimacs = comments + [f"p cnf {p(n,9)} {len(clauses)}"]
    dimacs.extend(" ".join(map(str,row))+" 0" for row in clauses)
    print(n,"options,",conflicts,"conflicts,",p(n,9),"variables,",len(clauses),"clauses")
    print("chosen options",sorted(v for v in truth if v<=n))
    return ("\n".join(dimacs)+"\n").encode("ascii")

def check_fold(t, selected):
    redirect = {}
    work = [row[:] for row in t]
    for a,b,hs in selected:
        redirect[b] = a
        for d,h in enumerate(hs):
            if h is not None:
                work[a][d] = (d,"R",h)
    before = compact(work,set(range(len(work)))-redirect.keys(),redirect)
    assert len(before) == 231 and reachable(before) == set(range(231))
    return before

def guard(t,steps):
    q = head = 0
    ones = set()
    for _ in range(steps):
        w,d,q = t[q][int(head in ones)]
        (ones.add if w else ones.discard)(head)
        head += 1 if d=="R" else -1
    return q,head,{x-head for x in ones}

def launch(t,proof):
    assert proof["template"] == 0 and proof["old_boot"] == [0,113,114]
    assert proof["deleted"] == [113,114] and proof["old_exit_target"] == 135
    assert proof["old_guard_step"] == 16 and proof["new_guard_step"] == 19
    assert proof["old_guard_state"] == proof["new_guard_state"] == 10
    assert proof["translation"] == -5 and proof["states"] == 229
    assert guard(t,16) == (10,-2,set(range(1,7)))
    assert reachable(t,10) == set(range(231)) - {0,113,114}
    work = [row[:] for row in t]
    work[0] = [(1,"L",135),(1,"L",10)]
    result = compact(work,set(range(231))-{113,114})
    assert guard(result,19) == (10,-7,set(range(1,7)))
    assert reachable(result) == set(range(229))
    assert [(q,b) for q,row in enumerate(result) for b,tr in enumerate(row)
            if tr is None] == [(44,0)]
    return result

def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("source",type=Path)
    ap.add_argument("--emit-cnf",type=Path)
    args = ap.parse_args()
    spec = (here/"layout.json").read_bytes()
    assert digest(spec) == "868756e40082b8ddc177dc303664c8a701075dfb7d72c995a69e5a1092129059"
    plan = json.loads(spec)
    t = unfold(args.source,plan)
    selected = [(a,b,tuple(hs)) for a,b,hs in plan["folds"]]
    cnf = sat_check(candidates(t),selected)
    if (here/"folds.cnf").is_file():
        assert (here/"folds.cnf").read_bytes() == cnf
    if args.emit_cnf:
        with args.emit_cnf.open("xb") as out:
            out.write(cnf)
    print("folds.cnf",digest(cnf))
    pre = check_fold(t,selected)
    assert digest(encode(pre)) == plan["boot"]["source_sha256"]
    if (here/"preboot.tbl").is_file():
        assert (here/"preboot.tbl").read_bytes() == encode(pre)
    result = launch(pre,plan["boot"])
    assert (here/"machine.tbl").read_bytes() == encode(result)
    assert digest(encode(result)) == plan["boot"]["table_sha256"]
    if (here/"machine.tm").is_file():
        assert (here/"machine.tm").read_bytes() == encode(result,True)
    print("machine.tbl",digest(encode(result)))
    print("PASS 240 states, 9 folds, 231 states, 2 launch states removed, 229 states")

if __name__=="__main__":
    main()

