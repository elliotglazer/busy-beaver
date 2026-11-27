"""Independent checks of pointwise steps and the archived ray algebra.

The ordinary-FOL theorem is proved in REVERSED-CADJ-ADAPTER.md. These finite
checks validate its Boolean steps and orientation distinction, not native
quantifier instantiation or a literal machine.
"""
from pathlib import Path
import hashlib, importlib.util, itertools, json, sys

OUT = Path(__file__).resolve().parent
OLD = Path('C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization')
MODEL = OLD/'lanes/equality-seed/full-q-n-calculus/cadj_no_symmetry_model.py'
spec = importlib.util.spec_from_file_location('archived_ray_model', MODEL)
model = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = model
spec.loader.exec_module(model)  # guarded main is not run; reference is read-only

checks = {}
count = 0
for r, e in itertools.product((False, True), repeat=2):
    if not (r and e):
        assert ((not r) or e) == (not r)
        count += 1
checks['complement_under_irr_transport'] = count
count = 0
for a, b in itertools.product((False, True), repeat=2):
    if ((not a) or b) and (a or (not b)):
        assert a == b
        count += 1
checks['column_equality_from_row_complements'] = count
count = 0
for ea, eb, za, zb in itertools.product((False, True), repeat=4):
    if za == ea and zb == eb and za == zb:
        assert ea == eb
        count += 1
checks['masked_point_equivalence'] = count

g = model.ghost(model.Row(1, 0, frozenset()))
p = model.canonical(g.profile)
d = model.canonical((0, 0))
assert model.E(g,p) and model.R(p,d) and not model.R(g,d)
assert model.E(p,p) and not model.E(p,g)
assert model.R(d,p) and model.R(d,g)
objects = [g,p,d] + [model.canonical((o,n)) for o in (0,1) for n in range(-2,3)]
cadj_checks = 0
for x,y in itertools.product(objects, repeat=2):
    z = model.cadj(x,y)
    assert not model.R(z,z)
    for pt in model.events([x.row,z.row],[y.profile[1]]):
        assert z.row.has(pt) == ((not x.row.has(pt)) or
                                (y.canonical and pt == y.profile))
    cadj_checks += 1

report = {
    'status': 'ORDINARY_FOL_POINT_ORIENTATION_REVIEW',
    'boolean_lemmas': checks,
    'original_cadj_whole_line_tuple_checks': cadj_checks,
    'original_reverse_container_counterexample_verified': True,
    'old_model_reversed_cadj_obstruction_verified': True,
    'reversed_cadj_symmetry': 'CONVENTIONAL_ORDINARY_FOL_PROOF_ONLY',
    'native_symmetry_derivation': False,
    'B_literal_halting_iff': False,
    'new_machine': False,
    'source_model_sha256': hashlib.sha256(MODEL.read_bytes()).hexdigest(),
    'note_sha256': hashlib.sha256((OUT/'REVERSED-CADJ-ADAPTER.md').read_bytes()).hexdigest(),
}
(OUT/'cadj-orientation-review.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
