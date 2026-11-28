"""Bind the numerical proof statements to the literal archived machines."""
import argparse
import hashlib
import json
from pathlib import Path

TABLES = (
    ("Q", 75239, "research-notes/sefa-bb-determination-20261127/q/b-champion-radius4/q75239.tm", "0"),
    ("EFA", 1732, "research-notes/sefa-bb-determination-20261127/efa/machine/efa1732.tm", "0"),
    ("SEFA", 322, "machines/sefa322/sefa322.tm", "0"),
    ("PRA", 235, "machines/pra235/pra235/machine.tm", "0"),
    ("PA", 184, "machines/pa184/pa184.tm", "0"),
    ("Z", 1480, "machines/z1480/fused-hill.tm", "0"),
    ("ZF/ZFC", 192, "machines/zf192/machine.tm", "0"),
    ("NF", 173, "upstream/wlad-svennik/notes/nf-bb173/NF_173.tm", "k:74"),
    ("NF+AxCount", 182, "upstream/wlad-svennik/notes/nf-axcount-bb182/machine.tm", "k:74"),
    ("NF+CS", 197, "upstream/wlad-svennik/notes/nf-cs-bb197/NF_CS_197.tm", "k:64"),
    ("C0", 198, "upstream/wlad-svennik/notes/c0-198/C0_198.tm", "k:64"),
    ("C0 direct", 198, "upstream/wlad-svennik/notes/c0-198/C0_198_direct.tm", "k:64"),
)

def inspect(data, expected_states, expected_start):
    rows = {}
    start = "0"
    for line in data.decode("ascii").splitlines():
        if line.startswith("#! start "):
            start = line.split()[2]
        elif line and not line.startswith("#"):
            source, read, write, move, target = line.split()
            if read not in {"0","1"} or write not in {"0","1"} or move not in {"L","R"}:
                raise ValueError("alphabet")
            if (source, read) in rows:
                raise ValueError("duplicate row")
            rows[source, read] = target
    states = {source for source, _ in rows}
    terminal = set(rows.values()) - states
    if len(states) != expected_states or len(rows) != 2 * len(states) or len(terminal) != 1:
        raise ValueError("state or transition count")
    if start != expected_start or start not in states:
        raise ValueError("start")
    return {"working_states":len(states), "rows":len(rows), "start":start, "terminal":terminal.pop()}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("checkout", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = []
    for theory, count, relative, start in TABLES:
        data = (args.checkout / relative).read_bytes()
        entry = inspect(data, count, start)
        duplicate = next(line for line in data.splitlines() if line and not line.startswith(b"#"))
        try:
            inspect(data + b"\n" + duplicate + b"\n", count, start)
        except ValueError as error:
            if str(error) != "duplicate row":
                raise
        else:
            raise ValueError("duplicate row was accepted")
        result.append(dict(theory=theory, path=relative, sha256=hashlib.sha256(data).hexdigest(),
                           **entry, duplicate_row_control="rejected"))
    text = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_bytes(text.encode("ascii"))
    print(text, end="")

if __name__ == "__main__":
    main()
