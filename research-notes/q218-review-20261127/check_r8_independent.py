"""Independent replay of the unguarded R8 lemma against the pinned library."""
import copy
import hashlib
import json
import sys
from pathlib import Path

PIN = "65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c"
DEFAULT = Path("C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json")
class AuditError(Exception):
    pass

def need(condition, message):
    if not condition:
        raise AuditError(message)

def replay(cert, library):
    need(len(cert["templates"]) == 1, "exactly one lemma")
    lemma = cert["templates"][0]
    need(lemma["guards"] == [] and lemma["disequalities"] == [], "unguarded lemma")
    need(lemma["parameters"] == [0, 1, 2, 3], "parameter order")
    local_cache = {}
    def local(i):
        need(isinstance(i, int) and 0 <= i < len(cert["terms"]), "local term ID")
        if i not in local_cache:
            term = cert["terms"][i]
            if term[0] == "VAR":
                local_cache[i] = ("VAR", term[2])
            else:
                need(term[0] == "I" and len(term) == 3, "local constructor")
                need(all(isinstance(j, int) and j < i for j in term[1:]), "term DAG order")
                local_cache[i] = ("I", *(local(j) for j in term[1:]))
        return local_cache[i]
    def instantiate(i, binding):
        if i in binding:
            return binding[i]
        term = library["terms"][i]
        need(term[0] != "VAR", "unbound library parameter")
        if term[0] == "NUM":
            return tuple(term)
        return (term[0], *(instantiate(j, binding) for j in term[1:]))
    prior = []
    counts = {"CALL": 0, "MP": 0}
    for index, row in enumerate(lemma["proof"]):
        conclusion = local(row["formula"])
        if row["rule"] == "CALL":
            name, args, evidence = row["args"]
            need(name in {"composition", "exchange", "peirce", "k"}, "unexpected callee")
            callees = [item for item in library["templates"] if item["name"] == name]
            need(len(callees) == 1, "unique saved callee")
            callee = callees[0]
            need(callee["guards"] == [] and callee["disequalities"] == [] and evidence == [], "callee guards")
            need(len(args) == len(callee["parameters"]), "call arity")
            binding = dict(zip(callee["parameters"], map(local, args)))
            need(conclusion == instantiate(callee["output"], binding), "literal call endpoint")
        elif row["rule"] == "MP":
            major, minor = row["args"]
            need(0 <= major < index and 0 <= minor < index, "earlier MP rows")
            formula = prior[major]
            need(formula[0] == "I" and formula[1] == prior[minor] and formula[2] == conclusion, "literal MP")
        else:
            raise AuditError("unexpected primitive row")
        counts[row["rule"]] += 1
        prior.append(conclusion)
    var = lambda name: ("VAR", name)
    imp = lambda a, b: ("I", a, b)
    expected = imp(imp(imp(var("c"), var("u")), var("a")),
                   imp(imp(var("a"), var("c")), imp(var("b"), var("c"))))
    need(lemma["endpoint"] == len(prior) - 1, "last row endpoint")
    need(prior[lemma["endpoint"]] == expected == local(lemma["output"]), "exact R8 endpoint")
    need(len(prior) == 13 and len(cert["terms"]) == 25, "frozen sizes")
    return counts

def main():
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT
    certificate = Path(sys.argv[2]) if len(sys.argv) > 2 else Path(__file__).with_name("R8-CERTIFICATE.json")
    raw = source.read_bytes()
    need(hashlib.sha256(raw).hexdigest() == PIN, "library SHA256 pin")
    library = json.loads(raw)
    cert_raw = certificate.read_bytes()
    cert = json.loads(cert_raw)
    counts = replay(cert, library)
    corruptions = []
    bad = copy.deepcopy(cert)
    bad["templates"][0]["proof"][-1]["formula"] = 0
    corruptions.append(("wrong final formula", bad))
    bad = copy.deepcopy(cert)
    bad["templates"][0]["proof"][-1]["args"][1] = 0
    corruptions.append(("wrong minor premise", bad))
    bad = copy.deepcopy(cert)
    bad["templates"][0]["proof"][4]["args"][0] = 12
    corruptions.append(("forward major premise", bad))
    rejected = []
    for label, bad in corruptions:
        try:
            replay(bad, library)
        except AuditError:
            rejected.append(label)
        else:
            raise AuditError("accepted corruption: " + label)
    print(json.dumps({
        "status": "PASS",
        "library_sha256": PIN,
        "certificate_sha256": hashlib.sha256(cert_raw).hexdigest(),
        "rows": 13,
        "terms": 25,
        "counts": counts,
        "guards": 0,
        "disequalities": 0,
        "rejected_controls": rejected,
        "scope": "Exact supplied lemma replay against four pinned derived library endpoints; not a new primitive-library audit"
    }, indent=2))
if __name__ == "__main__":
    main()
