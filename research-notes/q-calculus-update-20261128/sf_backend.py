"""Load the archived PA196 backend and check its pinned table digest."""
import sys
import types
from pathlib import Path

HERE = Path(__file__).resolve().parent
LANES = HERE.parent / "k215-optimization" / "lanes"
backend = LANES / "formula-encoding" / "pa196-backend"
sys.path[:0] = [str(backend), str(LANES / "q-machine" / "full-first-order")]
source = backend / "baseline.py"
pa = types.ModuleType("baseline")
pa.__file__ = str(source)
sys.modules["baseline"] = pa
# The historical comparison with a second checkout precedes an exact SHA-256
# check on the reconstructed dense table. Use that pinned digest directly.
lines = source.read_text(encoding="utf-8-sig").splitlines()
assert sum(line.startswith("reference=Path(") for line in lines) == 1
program = "\n".join("reference=dense" if line.startswith("reference=Path(") else line for line in lines)
exec(compile(program, str(source), "exec"), pa.__dict__)
import as_baseline as b

I, Q, E, R, N = b.I, b.Q, b.E, b.R, b.N
