"""Check the 180-state table against the pinned December 2 NFCS181 ZIP.

Run python -B verify.py /path/to/NF_CS_181_Verification_2026-12-02.zip.
Only an exact digest match is unpacked and executed. The input is never edited.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile

import product

HERE = Path(__file__).resolve().parent
ARCHIVE = "NF_CS_181_Verification_2026-12-02.zip"
DIGEST = "5779f6ba8cd76760fb54d363577d2400c52902a1e174cccb53e4c447fdf410a4"
SOURCE = "d2e5d24a717180aac6ea990457311c9b192a8eb454463fbf4fab162caa1f0228"


def load(path):
    return json.loads(path.read_bytes())


def write(path, data):
    path.write_bytes((json.dumps(data, indent=2)+"\n").encode("ascii"))


def reconstruct(original):
    """Check the original row numbering, then compact the reachable labels."""
    table = product.read(original, 181, product.OLD)
    edits = load(HERE/"edits.json")
    assert len(edits) == 39
    for key, v in edits.items():
        q, b = divmod(int(key), 2)
        assert 36 <= q < 168 and type(v) is int and 4 <= v < 4*181
        new = (v//2 % 2, 2*(v % 2)-1, v//4)
        assert new != table[q,b]
        table[q,b] = new
    seen, todo = set(), [0]
    while todo:
        q = todo.pop()
        if q in seen or q == 181:
            continue
        seen.add(q)
        todo.extend(table[q,b][2] for b in (0,1))
    assert set(range(181)) - seen == {138}
    order = sorted(seen)
    rename = {q:i for i,q in enumerate(order + [181])}
    lines = []
    for q in order:
        for b in (0,1):
            w, d, r = table[q,b]
            lines.append(f"{rename[q]} {b} {w} {'R' if d == 1 else 'L'} {rename[r]}\n")
    data = "".join(lines).encode("ascii")
    assert data == (HERE/"machine.tm").read_bytes()
    assert hashlib.sha256(data).hexdigest() == product.NEW
    return data, order, rename


def check(path):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        with path.open("rb") as stream:
            if hashlib.sha256(stream.read()).hexdigest() != DIGEST:
                raise ValueError("Incorrect reference archive SHA-256")
            stream.seek(0)
            with zipfile.ZipFile(stream) as z:
                z.extractall(root)
        work = root/"NFCS181"
        generated, order, rename = reconstruct(work/"candidate.tm")
        paired = product.verify(work, HERE/"machine.tm")
        assert paired["paired_entries"] == 4128
        # Update only the input table and its identification/renaming records
        # in this disposable copy. All original verifier programs are unchanged.
        seed = load(work/"seed.json")
        assert (seed["states"], seed["root"], seed["hash"]) == (181, 180, product.OLD)
        assert seed["source_hash"] == SOURCE
        seed.update(states=len(order), root=rename[seed["root"]], hash=product.NEW)
        naming = load(work/"candidate.map.json")
        ids = naming["original_ids"]
        assert len(ids) == len(set(ids)) == 181
        naming["original_ids"] = [ids[q] for q in order]
        write(work/"seed.json", seed)
        write(work/"candidate.map.json", naming)
        (work/"candidate.tm").write_bytes(generated)
        proc = subprocess.run([sys.executable, "-B", "verify.py"], cwd=work,
                              check=True, stdout=subprocess.PIPE)
        replay = json.loads(proc.stdout)
        original = load(work/"verified.json")
        expected = dict(original, states=180, table_sha256=product.NEW)
        assert replay == expected
        assert replay["status"] == "PASS_COMPLETE" and replay["source_sha256"] == SOURCE
    return {"status":"PASS", "parent_archive_sha256":DIGEST,
            "removed_state":138, "original_numbering_edits":39,
            "original_verifier_on_new_machine":replay, "controller_product":paired}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, nargs="?", default=Path(ARCHIVE))
    receipt = check(parser.parse_args().archive)
    previous = HERE/"verified.json"
    if previous.exists():
        assert load(previous) == receipt
    print(json.dumps(receipt, sort_keys=True, indent=2))

