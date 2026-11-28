"""Rebuild and replay Z219 using the standard library and the repository's ordinary Z donor."""
import hashlib
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
DONOR = HERE.parent / "z-native-k-20261128"
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(DONOR))
from verify_release import assemble, blank, emit, gate, live_arms, read_table, replay, squares, startup, verify
from build import DEC, I, window
import tiles


def serialize(rows):
    return "".join(
        f"{q} {bit} {write} {'R' if direction == 1 else 'L'} {target}\n"
        for (q, bit), (write, direction, target) in sorted(rows.items())
    ).encode("ascii")


def tree(value):
    return value if isinstance(value, str) else tuple(map(tree, value))


def execute(rows, state, head, bits, stop):
    for steps in range(451):
        if steps and stop(state, head):
            return state, head, bits
        assert 0 <= head < 47
        bit = bits >> head & 1
        write, direction, state = rows[state, bit]
        bits ^= (bit ^ write) << head
        head += direction
    raise AssertionError("Source boundary was not reached")


def verify_windows(raw, final, sites, label):
    def compare(state, head, bits, operation):
        def stop(f):
            if operation == "halt":
                return lambda q, h: q == f(192)
            if operation == "jump":
                return lambda q, h: (q, h) == (f(157), 38)
            return lambda q, h: h == 0

        q, h, tape = execute(raw, state, head, bits, stop(lambda q: q))
        actual = execute(final, label(state), head, bits, stop(label))
        assert actual == (label(q), h, tape)
        return q, tape

    count = 0
    for address, (instruction, successors) in sites.items():
        operation = instruction[0]
        state, bits = compare(157, 38, window(address), operation)
        count += 1
        if operation == "jump":
            assert bits == window(successors[0])
        elif operation in ("inc", "dec"):
            assert state == (I if operation == "inc" else DEC)[instruction[1] + 2]
            exits = [(117, successors[0])] if operation == "inc" else [(129, successors[0]), (117, successors[1])]
            for state, target in exits:
                _, result = compare(state, 1, bits | 1, "jump")
                assert result == window(target)
                count += 1
        else:
            assert operation == "halt" and state == 192
    return count


def check_table(certificate, meta, word, filename, size, startup_steps):
    trees = iter(map(tree, certificate["trees"]))
    original_chunks = tiles.chunks
    try:
        tiles.chunks = lambda words, prefixes, seed: [next(trees) for _ in prefixes]
        raw, sites = emit(word, meta["cuts"], meta["layout"])
    finally:
        tiles.chunks = original_chunks
    assert next(trees, None) is None
    donor_windows, used = replay(raw, sites)
    boot = blank(raw)
    covered = live_arms(raw, used, boot)
    projection = {int(k): v for k, v in certificate["projection"].items()}
    assert set(projection) == {q for q, _ in covered} | {raw[key][2] for key in covered}
    assert set(projection.values()) == set(range(222))
    assert projection[0] == 0 and {q for q in projection if projection[q] == 221} == {192}
    palette = {}
    for q, bit in sorted(covered):
        w, d, t = raw[q, bit]
        row = (w, d, projection[t])
        assert palette.setdefault((projection[q], bit), row) == row
    for q in range(221):
        for b in (0, 1):
            palette.setdefault((q, b), (b, 1, q))
    assert hashlib.sha256(serialize(palette)).hexdigest() == certificate["palette_sha256"]
    squares(raw, palette, projection, covered)
    redirect = dict(certificate["redirect_original_ids"])
    assert len(redirect) == 221 - size and not (set(redirect) & set(redirect.values()))
    def renumber(q):
        q = redirect.get(q, q)
        return q - sum(v < q for v in redirect)
    def label(q):
        return renumber(projection[q])

    rebuilt = {(renumber(q), b): (w, d, renumber(t)) for (q, b), (w, d, t) in palette.items() if q not in redirect}
    data = (HERE / filename).read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    assert serialize(rebuilt) == data and digest == certificate["sha256"]
    final = read_table(data, size)
    assert {q for q in projection if label(q) == size} == {192} and label(0) == 0
    kernel = set(I + DEC + [79, 96, 111, 118, 124, 125, 134, 117, 129])
    for q in kernel:
        for bit in (0, 1):
            w, d, t = raw[q, bit]
            assert final[label(q), bit] == (w, d, label(t))
    q, h, tape = startup(raw, boot)
    assert (q, h, len(tape), boot) == (157, -121, 186, 44269)
    assert startup(final, startup_steps) == (label(q), h, tape)
    checked = verify_windows(raw, final, sites, label)
    assert (checked, len(sites), len(kernel), len(covered)) == (9682, 4239, 29, 452)
    assert checked == donor_windows
    # Divert every incoming halt edge and verify that the halt-window test rejects the table.
    corrupted = {k: (w, d, k[0] if t == size else t) for k, (w, d, t) in final.items()}
    halt_sites = {k: v for k, v in sites.items() if v[0][0] == "halt"}
    assert halt_sites
    try:
        verify_windows(raw, corrupted, halt_sites, label)
    except (AssertionError, KeyError):
        pass
    else:
        raise AssertionError("Corrupted halt target passed the source-window check")
    receipt = dict(file=filename, states=size, rows=len(final), sha256=digest, windows=checked, sites=len(sites),
                          kernel_rows=2 * len(kernel), startup=startup_steps, head=h, one_cells=len(tape),
                          altered_halt_rejected=True)
    if size == 220:
        from rejoin import verify_rejoin
        receipt["rejoin"] = verify_rejoin(raw, sites, projection, palette, boot, redirect)
    return receipt


def main():
    certificate = json.loads((HERE / "certificate.json").read_bytes())
    meta = json.loads((DONOR / "release.json").read_bytes())[certificate["source"]]
    original = verify("Z222", meta)
    assert original["sha256"] == certificate["source_table_sha256"]
    word = assemble(gate(meta["mode"]))
    assert len(word) == 219
    results = [check_table(certificate, meta, word, "Z219.tm", 219, 44269)]
    historical = json.loads((HERE / "historical-220.json").read_bytes())
    for record in historical["variants"]:
        cert = {**historical, **record}
        results.append(check_table(cert, meta, word, record["file"], 220, record["startup"]))
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()

