from pathlib import Path
import hashlib, json, re, time

BASE = Path(__file__).resolve().parents[2]
OWN = Path(__file__).resolve().parent
SOURCE = BASE / "lanes/formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json"
SOURCE_HASH = "cb95a219e1f4fd9fbd620fd1667312ef31975c24457adf23a01c45fa86aee8bb"
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest() == SOURCE_HASH
rows = json.loads(SOURCE.read_text())
assert len(rows) == 4363
assert rows == sorted(rows, key=lambda row: row[0])
by_path = {p: (op, arg) for p, op, arg in rows}
assert len(by_path) == len(rows)
max_depth = max(map(len, by_path))
nodes, ids = [], {}

def tree(prefix):
    assert len(prefix) <= max_depth
    if prefix in by_path:
        return ("leaf", *by_path[prefix])
    result = ("node", tree(prefix + "0"), tree(prefix + "1"))
    if result not in ids:
        ids[result] = len(nodes)
        nodes.append(result)
    return result

root = tree("")
assert len(nodes) == 173 and ids[root] == 172
constructors = {"CI": "inc", "CD": "dec", "CB": "breakTo", "CC": "continueTo"}
def lean_ref(t):
    if t[0] == "node":
        return f"node{ids[t]}"
    _, op, arg = t
    if op == "CH":
        assert arg is None
        return "(.leaf .halt)"
    assert op in constructors
    assert isinstance(arg, int) and arg >= 0
    if op in ("CI", "CD"):
        assert arg < 9
    return f"(.leaf (.{constructors[op]} {arg}))"

header = """module
public import M6.TreeSite

/-!
The complete accepted K214 source tree. Its 4363 ordered leaves are exactly the
pinned pa-round2-0-0-h5swap.json rows. Shared branch definitions compress repeated
subtrees; neither source paths nor operations are omitted or replaced.
-/

@[expose] public section
namespace K214.Source.Program
open M6.Source M6.Source.PathTrie

"""
body = "\n".join(f"def node{i} : Tree := .node {lean_ref(t[1])} {lean_ref(t[2])}" for i, t in enumerate(nodes))
tail = """

/-- The entire accepted source, including startup, AX, MP and the scheduler. -/
def trie : Tree := node172

/-- Ordered source instructions on their full finite carrier. -/
def sites : Array Site := (flatten trie).toArray

theorem flatten_exact : flatten trie = sites.toList := by
  simp only [sites, List.toList_toArray]

theorem sites_count : sites.size = 4363 := by
  rw [sites, List.size_toArray, length_flatten]
  decide +kernel

theorem nthSite_sites (i : Nat) : nthSite trie i = sites[i]? := by
  simpa only [sites, List.getElem?_toArray] using nthSite_eq trie i

/-- Fast tree lookup has the exact source-array jump semantics. -/
theorem resolve_tree (i : Nat) :
    resolveAt sites i = (nthSite trie i).bind (M6.FastResolve.resolveTree trie) := by
  rw [nthSite_sites]
  unfold resolveAt
  rw [show M6.FastResolve.resolveTree trie = resolve sites from
    funext (M6.FastResolve.resolveTree_eq trie sites flatten_exact)]
  rfl

end K214.Source.Program
"""
source_dir = OWN / "Source"
source_dir.mkdir(exist_ok=True)
output = source_dir / "Program.lean"
output.write_text(header + body + tail, encoding="utf-8", newline="\n")

# Independently parse the emitted Lean grammar, then flatten its referenced DAG.
# This uses the actual bytes, not the generator's in-memory tree.
parsed = {}
ops_back = {v: k for k, v in constructors.items()}
def parse_ref(text):
    if re.fullmatch(r"node[0-9]+", text):
        return parsed[text]
    if text == "(.leaf .halt)":
        return ("leaf", "CH", None)
    m = re.fullmatch(r"\(\.leaf \(\.(inc|dec|breakTo|continueTo) ([0-9]+)\)\)", text)
    assert m, text
    return ("leaf", ops_back[m[1]], int(m[2]))
ref_pat = r"(node[0-9]+|\(\.leaf \.halt\)|\(\.leaf \(\.(?:inc|dec|breakTo|continueTo) [0-9]+\)\))"
for line in output.read_text().splitlines():
    if line.startswith("def node"):
        m = re.fullmatch(r"def (node[0-9]+) : Tree := \.node " + ref_pat + " " + ref_pat, line)
        assert m, line
        assert m[1] not in parsed
        parsed[m[1]] = ("node", parse_ref(m[2]), parse_ref(m[3]))
def flatten(t, prefix=""):
    if t[0] == "leaf":
        return [[prefix, *t[1:]]]
    return flatten(t[1], prefix + "0") + flatten(t[2], prefix + "1")
actual = flatten(parsed["node172"])
assert actual == rows
assert len(parsed) == 173
print(json.dumps({"status": "EXACT_LEAN_SOURCE_REPARSE_PASS", "source_sha256": SOURCE_HASH,
    "program_sha256": hashlib.sha256(output.read_bytes()).hexdigest(), "rows": len(actual),
    "shared_branches": len(parsed), "max_path_length": max_depth,
    "program_bytes": output.stat().st_size}))
