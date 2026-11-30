"""Run the release checks using only Python's standard library."""
import hashlib
import json
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parent
commands = (
    ("physical.py", "--mutation-test"),
    ("proofs/forward332.py",),
    ("proofs/check-wf332-proof.py",),
    ("proofs/check-raw-projections.py",),
    ("proofs/outgoing.py",),
    ("proofs/modal_rotation.py",),
    ("proofs/check-moved-witness.py",),
    ("proofs/check-gate-mutations.py",),
)

def verify_certificate_links():
    def read_json(name):
        return json.loads((root / name).read_text(encoding="utf-8"))

    physical = read_json("physical-certificate.json")
    source = read_json("source-and-covered.json")
    quotient = read_json("quotient.json")
    receipt = read_json("receipt.json")
    assert physical["gate"] == source["term"]
    assert physical["emitter"] == source["word"]
    word = json.dumps(source["word"], separators=(",", ":")).encode("ascii")
    assert hashlib.sha256(word).hexdigest() == receipt["wordSHA256"]
    table = (root / "machine.tm").read_bytes()
    assert hashlib.sha256(table).hexdigest() == receipt["sha256"] == quotient["sha256"]
    states = receipt["states"]
    assert states == quotient["size"] == 332
    projection = dict(zip(quotient["rawIDs"], quotient["map"], strict=True))
    projection[source["final"]] = states
    assert projection[0] == 0 and set(projection.values()) == set(range(states + 1))
    rows = {}
    for line in table.decode("ascii").splitlines():
        state, symbol, write, direction, target = line.split()
        rows[int(state), int(symbol)] = (int(write), {"L": -1, "R": 1}[direction], int(target))
    covered = set()
    for state, symbol, write, direction, target in source["live"]:
        assert rows[projection[state], symbol] == (write, direction, projection[target])
        covered.add((state, symbol))
    assert len(covered) == len(source["live"]) == receipt["covered"] == 681
    print("Literal gate, emitter and all 681 pre-fold transition equations agree.", flush=True)

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    verify_certificate_links()
    for command in commands:
        subprocess.run([sys.executable, "-B", *command], cwd=root, check=True)
