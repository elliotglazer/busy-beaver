"""Finite checks for ordinary_q_gamma_codec.py, not a B proof certificate."""
import hashlib
import importlib.util
import itertools
import json
from pathlib import Path
import sys
from ordinary_q_gamma_codec import BadCode, pack, unpack, bit_length_formula

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "busy-beaver-release/research-notes/k215-optimization/lanes/logical-basis/bb195-metatheory/ordinary-q-flat-verifier.py"
spec = importlib.util.spec_from_file_location("reviewed_g_checker", SOURCE)
g = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = g
spec.loader.exec_module(g)

counts = {"field_roundtrips": 0, "raw_integer_canonicality": 0,
          "valid_integer_codes": 0, "proof_stream_roundtrips": 0}
for length in range(5):
    for fields in itertools.product(range(5), repeat=length):
        encoded = pack(fields)
        assert unpack(encoded) == fields
        assert encoded.bit_length() == bit_length_formula(fields)
        counts["field_roundtrips"] += 1
for code in range(1, 65536):
    try:
        fields = unpack(code)
    except BadCode:
        pass
    else:
        assert pack(fields) == code
        assert code.bit_length() == bit_length_formula(fields)
        counts["valid_integer_codes"] += 1
    counts["raw_integer_canonicality"] += 1
assert pack(()) == 3
assert pack((0,)) == 21
assert pack((1,)) == 82
assert pack((0, 1)) == 186

rows = [(7, a, (i,)) for i, a in enumerate(g.EQ_AXIOMS)]
rows += [(8, a, (i,)) for i, a in enumerate(g.Q_AXIOMS)]
for row in rows:
    stream = g.fields([row])
    before = g.verify_fields(stream, require_refutation=False)
    decoded = list(unpack(pack(stream)))
    after = g.verify_fields(decoded, require_refutation=False)
    assert decoded == stream and before == after
    counts["proof_stream_roundtrips"] += 1

for label in (0, 1, 17, 255, 65536):
    a = g.Q(label, g.Eq(g.V(label), g.V(label)))
    aa = g.I(a, a)
    b = g.I(a, aa)
    c = g.I(a, g.I(aa, a))
    s = g.I(c, g.I(b, aa))
    proof = [(0, b, ()), (0, c, ()), (1, s, ()),
             (9, g.I(b, aa), (2, 1)), (9, aa, (3, 0))]
    stream = g.fields(proof)
    before = g.verify_fields(stream, require_refutation=False)
    decoded = list(unpack(pack(stream)))
    after = g.verify_fields(decoded, require_refutation=False)
    assert decoded == stream and before == after
    counts["proof_stream_roundtrips"] += 1

receipt = {"status": "PASS", "scope": "finite packing and preservation tests only",
    "counts": counts, "sha256": {
        p.name: hashlib.sha256(p.read_bytes()).hexdigest()
        for p in (HERE / "ordinary_q_gamma_codec.py", Path(__file__), SOURCE)
    }}
(HERE / "ordinary-q-gamma-codec-checks.json").write_text(
    json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
print(json.dumps(receipt, indent=2))
