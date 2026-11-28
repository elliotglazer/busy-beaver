"""Check the pinned physical and register inputs using only this checkout."""

import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PHYSICAL = ROOT / "research-notes/pointed-adjunction-20261128"
INPUTS = ROOT / "machines/pa184/inputs"


def node(script, *arguments):
    out = subprocess.check_output(["node", str(script), *map(str, arguments)], text=True)
    return json.loads(out)


def run():
    reports = node(PHYSICAL / "verify.cjs")
    results = [item for item in reports if item["workingStates"] == 191]
    if len(results) != 1:
        raise ValueError("Expected one result for 191 working states")
    physical = results[0]
    if physical["sha256"] != "42877eb6cbc27d48a66cb11cab2166ed55d8975360398c72795f3f028f8bb224":
        raise ValueError("Unexpected table digest")
    register = node(HERE / "pa/191-register-check.cjs", ROOT)
    expected = {"sites": 3966, "macroOperations": 274, "stackHeads": 9,
                "expressionNodes": 85, "negativeControls": 5}
    if register != expected:
        raise ValueError("Register grammar and mutation counts differ")

    with tempfile.TemporaryDirectory() as folder:
        scratch = Path(folder)
        packet = scratch / PHYSICAL.relative_to(ROOT)
        inputs = scratch / INPUTS.relative_to(ROOT)
        packet.mkdir(parents=True)
        inputs.mkdir(parents=True)
        for name in ("verify.cjs", "gate.cjs", "machine-191.tm", "machine-193.tm", "machine-196.tm"):
            shutil.copyfile(PHYSICAL / name, packet / name)
        for name in ("Program.lean", "source.json", "zf192.tm"):
            shutil.copyfile(INPUTS / name, inputs / name)
        table = packet / "machine-191.tm"
        rows = table.read_bytes().splitlines(keepends=True)
        fields = rows[0].split()
        fields[2] = b"1" if fields[2] == b"0" else b"0"
        rows[0] = b" ".join(fields) + b"\n"
        table.write_bytes(b"".join(rows))
        rejected = subprocess.run(["node", str(packet / "verify.cjs")],
                                  capture_output=True, text=True)
        if rejected.returncode == 0 or "literal output mismatch 191" not in rejected.stderr:
            raise ValueError("Expected rejection of the changed write in the 191-state table")
    return {"physical": physical, "register": register, "changedFirstWriteRejected": True}


if __name__ == "__main__":
    result = run()
    text = json.dumps(result, indent=2) + "\n"
    if sys.argv[1:] == ["--record"]:
        (HERE / "receipt.json").write_bytes(text.encode())
    elif sys.argv[1:]:
        raise SystemExit("usage: python reproduce.py [--record]")
    elif json.loads((HERE / "receipt.json").read_bytes()) != result:
        raise SystemExit("replay differs from the published receipt")
    print(text, end="")
