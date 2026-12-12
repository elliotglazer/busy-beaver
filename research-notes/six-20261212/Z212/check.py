"""Rebuild and verify the binary Z212 machine, using Python's standard library."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Verification requires Python assertions. Remove -O.")
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
if len(sys.argv) > 2:
    raise SystemExit("Usage: python -B check.py [path-to-research-notes]")
locations = ([Path(sys.argv[1]).resolve()] if len(sys.argv) == 2 else
             [HERE.parent.parent, HERE.parent])
source = next((d.resolve() / "sat-z-update-20261128" for d in locations
               if (d / "sat-z-update-20261128/verify.py").is_file()), None)
if source is None:
    raise SystemExit("Supply a research-notes directory containing the Z219 and Z222 donors.")
sys.path.insert(0, str(source))
import verify as z

Z219 = "4d9b74cb77d27b5dd71482c9c21230d17e9a9e46e4e104d42122b196b70a3f0a"
Z212 = "0c8a40c3ac3e2cd171536565c639dbbbf4daa410e3e5473adbe128258714086b"
REMOVE = {1, 181, 198, 200, 201, 214, 215}
# All identifiers in this patch are in the Z219 numbering.
PATCH = {
    (0, 0): (0, -1, 197),
    (2, 0): (1, -1, 8),
    (2, 1): (1, 1, 17),
    (158, 1): (1, -1, 2),
    (167, 1): (1, -1, 213),
    (182, 0): (0, -1, 2),
    (199, 0): (0, -1, 0),
    (212, 1): (0, -1, 69),
    (216, 1): (1, -1, 164),
    (218, 0): (0, 1, 77),
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def rebuild():
    data = (source / "Z219.tm").read_bytes()
    assert digest(data) == Z219
    table = z.read_table(data, 219)
    assert all(table[k] != row and k[0] not in REMOVE for k, row in PATCH.items())
    table.update(PATCH)
    order = [2] + [q for q in range(220) if q != 2 and q not in REMOVE]
    ren = {q: i for i, q in enumerate(order)}
    assert ren[2] == 0 and ren[219] == 212
    new = {(ren[q], bit): (w, d, ren[r]) for (q, bit), (w, d, r) in table.items()
           if q not in REMOVE}
    data = z.serialize(new)
    assert digest(data) == Z212 and data == (HERE / "Z212.tm").read_bytes()
    return z.read_table(data, 212), ren


def donor():
    cert = json.loads((source / "certificate.json").read_bytes())
    meta = json.loads((z.DONOR / "release.json").read_bytes())[cert["source"]]
    first = z.verify("Z222", meta)
    assert first["sha256"] == cert["source_table_sha256"]
    word = z.assemble(z.gate(meta["mode"]))
    assert len(word) == 219
    prior = z.check_table(cert, meta, word, "Z219.tm", 219, 44269)
    assert prior["sha256"] == Z219
    trees = iter(map(z.tree, cert["trees"]))
    original = z.tiles.chunks
    try:
        z.tiles.chunks = lambda words, prefixes, seed: [next(trees) for _ in prefixes]
        raw, sites = z.emit(word, meta["cuts"], meta["layout"])
    finally:
        z.tiles.chunks = original
    assert next(trees, None) is None
    redirect = dict(cert["redirect_original_ids"])

    def old(q):
        s = cert["projection"][str(q)]
        s = redirect.get(s, s)
        return s - sum(x < s for x in redirect)

    return raw, sites, old


def closed_kernel(raw, table, label):
    kernel = set(z.I + z.DEC + [79, 96, 111, 118, 124, 125, 134, 117, 129])
    agenda = list(kernel)
    seen, exits = set(), set()
    while agenda:
        q = agenda.pop()
        if q == 157 or q == 192:
            exits.add(q)
            continue
        if q in seen:
            continue
        seen.add(q)
        for bit in (0, 1):
            w, d, t = raw[q, bit]
            assert table[label(q), bit] == (w, d, label(t))
            agenda.append(t)
    assert len(kernel) == 29 and len(seen) == 36 and exits == {157}
    images = {label(q) for q in seen}
    assert len(images) == 36 and images.isdisjoint({0, label(157), 212})
    return images


class Traced(dict):
    def __init__(self, table):
        super().__init__(table)
        self.counts = Counter()

    def __getitem__(self, k):
        self.counts[k] += 1
        return super().__getitem__(k)


def reject(test):
    try:
        test()
    except (KeyError, AssertionError):
        return
    raise AssertionError("A negative control was accepted")


def main():
    table, ren = rebuild()
    raw, sites, old = donor()

    def label(q):
        return ren[old(q)]

    assert (label(157), label(117), label(129), label(192)) == (154, 114, 126, 212)
    previous = z.read_table((source / "Z219.tm").read_bytes(), 219)
    assert len(closed_kernel(raw, previous, old)) == 36
    kernel = closed_kernel(raw, table, label)
    startup = Traced(table)
    q, h, tape = z.startup(raw, 44269)
    assert (q, h, len(tape)) == (157, -121, 186)
    target = (label(q), h, tape)
    assert z.startup(startup, 44189) == target
    assert startup.counts[0, 0] == 1
    bits = sum(1 << (x - h + 38) for x in tape if h - 38 <= x < h + 9)
    assert [p for p in sites if z.window(p) == bits] == ["100000"]
    assert all(dest in sites for _, destinations in sites.values() for dest in destinations)
    kinds = Counter(inst[0] for inst, _ in sites.values())
    assert kinds == dict(inc=2181, dec=1631, jump=426, halt=1)
    prepared = Traced(table)
    checked = z.verify_windows(raw, prepared, sites, label)
    assert checked == 9682 and len(sites) == 4239 and prepared.counts[0, 0] == 0
    used = set(prepared.counts) | set(startup.counts)
    assert used == set(table)

    def launch():
        altered = dict(table)
        altered[0, 0] = (0, -1, table[0, 0][2])
        assert z.startup(altered, 44189) == target

    reject(launch)
    bad = dict(table)
    k = label(128), 0
    w, d, t = bad[k]
    bad[k] = 1 - w, d, t
    reject(lambda: closed_kernel(raw, bad, label))
    diverted = {k: (w, d, k[0] if t == 212 else t) for k, (w, d, t) in table.items()}
    halts = {k: row for k, row in sites.items() if row[0][0] == "halt"}
    reject(lambda: z.verify_windows(raw, diverted, halts, label))

    result = dict(file="Z212.tm", states=212, rows=len(table), sha256=Z212, parent_sha256=Z219,
                  startup=44189, donor_startup=44269, root=target[0], head=h, one_cells=len(tape),
                  startup_address="100000", gate_operations=219, sites=len(sites),
                  instructions=dict(sorted(kinds.items())), windows=checked, kernel_rows=58,
                  closed_kernel_rows=2*len(kernel), prior_kernel_rows=72, launch_row_uses=1, rows_observed=len(used),
                  corrupt_launch_rejected=True, corrupt_scan_rejected=True, diverted_halt_rejected=True)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
