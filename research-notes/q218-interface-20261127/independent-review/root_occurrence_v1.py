"""Independent immutable-occurrence check; no use of replay or Objects.match."""
import hashlib, json, random, sys
from pathlib import Path
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent
sys.path.insert(0, str(SOURCE))
from live_interface import EMPTY, RULES, TAGS, ARITY, step
from active_ui import construct
from interface_checks import Builder, make_tree, checked_suffix
from general_ui import LocalUI
from horn import obj, q
BY_NAME = {r[0]: i for i, r in enumerate(RULES)}

class Concrete:
    def __init__(self):
        self.heap, self.rows, self.live, self.facts = [], [], [], []
    def pattern(self, p, oid, env):
        assert 0 <= oid < len(self.heap)
        if isinstance(p, str):
            if p in env: return env[p] == oid
            env[p] = oid
            return True
        r = self.heap[oid]
        return len(r) == len(p) and r[0] == p[0] and all(
            self.pattern(a,b,env) for a,b in zip(p[1:],r[1:]))
    def atom(self, p, f, env):
        return len(p) == len(f) and p[0] == f[0] and all(
            self.pattern(a,b,env) for a,b in zip(p[1:],f[1:]))
    def apply(self, op):
        kind,*a = op
        if kind == "new":
            tag,*ids = a
            assert tag in TAGS and len(ids) == ARITY[tag]
            self.heap.append((tag,*(self.live[j] for j in ids)))
            self.live.append(len(self.heap)-1)
        elif kind == "drop_obj": self.live.pop(a[0])
        elif kind == "drop_fact": self.facts.pop(a[0])
        else:
            assert kind == "derive"
            rid,ids,refs = a
            _,head,body = RULES[rid]
            f = (head[0],*(self.live[j] for j in ids))
            rs = tuple(self.facts[j] for j in refs)
            env = {}
            assert self.atom(head,f,env), ("bad concrete head",RULES[rid][0])
            assert len(body) == len(rs)
            assert all(self.atom(p,self.rows[j][1],env) for p,j in zip(body,rs))
            assert all(0 <= j < len(self.rows) for j in rs)
            self.rows.append((rid,f,rs))
            self.facts.append(len(self.rows)-1)
    def invariant(self, state):
        objects,facts = state
        assert len(objects) == len(self.live) and len(facts) == len(self.facts)
        assert len(set(self.live)) == len(self.live)
        for i,r in enumerate(objects):
            actual = self.heap[self.live[i]]
            assert r[0] == actual[0] and len(r) == len(actual)
            for slot,child in zip(r[1:],actual[1:]):
                assert slot == -1 or 0 <= slot < i
                if slot != -1: assert self.live[slot] == child, "rebound edge"
        for i,f in enumerate(facts):
            assert (f[0],*(self.live[j] for j in f[1:])) == self.rows[self.facts[i]][1]
        return True

def audit(path):
    c,s = Concrete(),EMPTY
    for op in path:
        s = step(s,op)
        assert s is not None
        c.apply(op)
        c.invariant(s)
    return c,s
def rejects(fn):
    try: fn()
    except (AssertionError,IndexError): return True
    return False
def random_path(rng,length):
    s,path = EMPTY,[]
    for _ in range(length):
        no,nf = len(s[0]),len(s[1])
        kind = rng.choice(["new"]*4+["drop_obj"]*3+["drop_fact"]+["derive"]*3)
        if kind == "new":
            tag = rng.choice(TAGS)
            if ARITY[tag] and not no: continue
            op = (kind,tag,*(rng.randrange(no) for _ in range(ARITY[tag])))
        elif kind == "drop_obj":
            if not no: continue
            op = (kind,rng.randrange(no))
        elif kind == "drop_fact":
            if not nf: continue
            op = (kind,rng.randrange(nf))
        else:
            rid = rng.randrange(len(RULES))
            _,head,body = RULES[rid]
            if not no or (body and not nf): continue
            op = (kind,rid,tuple(rng.randrange(no) for _ in head[1:]),
                  tuple(rng.randrange(nf) for _ in body))
        target = step(s,op)
        if target is not None: s = target; path.append(op)
    return path

def main():
    paths = [construct(k).path for k in (2,3,9,17,33)]
    for k in (3,11,25):
        a = q.Eq(q.Mul(q.Var(k),q.Add(q.Var(0),q.Z)),q.Succ(q.Var(k+1)))
        for j in reversed(range(k)):
            a = (q.Exists if j%3 else q.All)(j,a)
        b = Builder()
        checked_suffix(b,make_tree(b,obj(a)))
        paths.append(b.path)
        paths.append(LocalUI(a).build().path)
    rng = random.Random(20261127)
    paths.extend(random_path(rng,96) for _ in range(256))
    counts = {}; total_actions = total_rows = 0
    for path in paths:
        c,_ = audit(path)
        total_actions += len(path); total_rows += len(c.rows)
        for rid,_,_ in c.rows:
            name = RULES[rid][0]; counts[name] = counts.get(name,0)+1
    controls = {}
    b = Builder(); f,o = b.new("F"),b.new("O")
    parent = b.new("I",f,o); b.drop(o); b.new("Z")
    c,s = audit(b.path)
    controls["stale_edge_cannot_match_metavariable"] = step(
        s,("derive",BY_NAME["EF"],(b.objects.index(parent),),())) is None
    rows = list(s[0]); i = b.objects.index(parent)
    rows[i] = (rows[i][0],rows[i][1],len(rows)-1)
    controls["reanimated_stale_edge_detected"] = rejects(lambda:c.invariant((tuple(rows),s[1])))
    b = Builder(); f,o = b.new("F"),b.new("O")
    root = b.new("I",f,o); b.derive("EF",(root,),())
    c,s = audit(b.path)
    controls["fact_argument_cannot_be_dropped"] = step(s,("drop_obj",b.objects.index(root))) is None
    controls["fact_rebinding_detected"] = rejects(
        lambda:c.invariant((s[0],(("Th",b.objects.index(o)),))))
    inner = b.new("I",o,o); wrong = b.new("I",f,inner)
    controls["repeated_variable_requires_same_occurrence"] = step(
        b.state,("derive",BY_NAME["K"],(b.objects.index(wrong),),())) is None
    a,d = b.new("O"),b.new("O")
    controls["different_equal_label_occurrences_do_not_prove_Ne"] = all(
        step(b.state,("derive",rid,(b.objects.index(a),b.objects.index(d)),
                      tuple(0 for _ in body))) is None
        for rid,(_,head,body) in enumerate(RULES) if head[0] == "Ne")
    assert all(controls.values()), controls
    pins = ["live_interface.py","schedule_compiler.py","interface_checks.py","active_ui.py",
            "general_ui.py","delta_codec.py","LOCAL-UI-AND-SCHEDULING.md",
            "../q183-20261127/object_chart.py",
            "../consistency-calculus-20261119/q/astra62/horn.py",
            "../consistency-calculus-20261119/q/astra62/DAG-UI.md",
            "../consistency-calculus-20261119/q/astra62/DAG-QUANTIFIER.md",
            "../consistency-calculus-20261119/review/q-dag-proof-simulation-review.txt"]
    result = {"format":"q-live-interface-independent-occurrence-review-v1","date":"2026-11-27",
      "status":"passed","paths":len(paths),"actions_checked":total_actions,
      "ground_rows_checked":total_rows,"ground_rule_counts":counts,"negative_controls":controls,
      "source_sha256":{p:hashlib.sha256((SOURCE/p).read_bytes()).hexdigest() for p in pins},
      "scope":"Finite original-interface occurrence invariants. No whole-proof logarithmic bound, full ordinary proof printer, physical TM, or B-qualified champion."}
    (HERE/"occurrence-check.json").write_bytes((json.dumps(result,indent=2)+"\n").encode("utf-8"))
    print(json.dumps(result,indent=2))
if __name__ == "__main__": main()
