"""Independent theorem-bank bit-cost and entry-validation fixtures."""
from pathlib import Path
import sys,json,hashlib
BASE=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(BASE/"q218-interface-20261127"))
import theorem_bank as tb
from delta_codec import encode,gamma
from theorem_bank_checks import ordinary_bank

costs=[]
for k in (4,6,8,10,12):
    size=1<<k
    d=tb.Objects()
    old=0
    while len(d.nodes)<size:
        old=d.intern(("L",old))
    tb.validate_dictionary(d)
    state=tb.START
    for j in range(size-k,size):
        state=tb.transition(d,set(),state,("import",j))
        assert state is not None
    base,marks=state
    wire=encode(base)+"".join("0" if j<0 else "1"+gamma(j) for j in marks)
    payload=sum(tb.gamma_bits(j) for j in marks)
    assert len(wire)==tb.cost(state)
    assert payload>=k*(2*k-1)
    costs.append({"dictionary_nodes":size,"live_named_objects":k,
                  "base_wire_bits":len(encode(base)),"mark_flags":len(marks),
                  "global_id_bits":payload,"total_bits":tb.cost(state)})

# Existing valid module generator, rerun as a separate boundary check.
d,rows,modules,peak=ordinary_bank(17)
ground,proof,bank=tb.replay_modules(d,modules)
assert len(rows)==len(proof)==40 and len(bank)==20

def malformed(kind):
    d=tb.Objects()
    if kind=="cycle":d.nodes.append(("I",2,1))
    elif kind=="forward":d.nodes.extend([("L",3),("L",0)])
    elif kind=="arity":d.nodes.append(("I",0))
    elif kind=="tag":d.nodes.append(("UNKNOWN",))
    elif kind=="duplicate":d.nodes.append(("O",))
    elif kind=="bool-child":d.nodes.append(("L",True))
    elif kind=="prefix":d.nodes[0]=("Z",)
    elif kind=="reverse-index":
        d.ids[("O",)]=1
        return d
    d.ids={node:i for i,node in enumerate(d.nodes)}
    return d

rejected=[]
for kind in ("cycle","forward","arity","tag","duplicate","bool-child","prefix","reverse-index"):
    for endpoint in ("explore","phases","replay"):
        dd=malformed(kind)
        try:
            if endpoint=="explore":tb.explore(dd,set(),0)
            elif endpoint=="phases":tb.phases(dd,0)
            else:tb.replay_modules(dd,[])
        except ValueError:rejected.append(kind+":"+endpoint)
        else:raise AssertionError("accepted invalid dictionary "+kind+":"+endpoint)

report={"status":"PASS","source_sha256":hashlib.sha256((BASE/"q218-interface-20261127/theorem_bank.py").read_bytes()).hexdigest(),
        "name_payload_examples":costs,"valid_module_rows":len(proof),"valid_module_theorems":len(bank),
        "valid_module_peak_bits":peak,"entry_rejections":rejected,
        "scope":"exact current state cost; examples do not disprove existence of alternate low-width schedules"}
(BASE/"q218-review-20261127/bank-cost-independent.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
print(json.dumps(report))
