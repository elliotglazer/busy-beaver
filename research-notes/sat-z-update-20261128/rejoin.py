"""Reconstruct every radius-five context for control 35 and replay each local substitution."""
from build import DEC, I, window

RADIUS = 5
WIDTH = 2 * RADIUS + 1
FULL = (1 << WIDTH) - 1


def contexts(raw, sites, projection, boot, victim):
    patterns = set()

    def run(q, h, bits, stop):
        for step in range(451):
            if step and stop(q, h):
                return q, bits
            assert 0 <= h < 47
            if projection[q] == victim:
                shift = h - RADIUS
                lo, hi = max(0, -shift), min(WIDTH, 47 - shift)
                known = ((1 << hi) - 1) ^ ((1 << lo) - 1)
                value = ((bits >> shift) if shift >= 0 else (bits << -shift)) & known
                free = FULL ^ known
                sub = free
                while True:
                    patterns.add(value | sub)
                    if sub == 0:
                        break
                    sub = (sub - 1) & free
            b = bits >> h & 1
            w, d, q = raw[q, b]
            bits ^= (w ^ b) << h
            h += d
        raise AssertionError("Source boundary was not reached")

    for p, (instruction, successors) in sites.items():
        op = instruction[0]
        if op == "jump":
            stop = lambda q, h: (q, h) == (157, 38)
        elif op == "halt":
            stop = lambda q, h: q == 192
        else:
            stop = lambda q, h: h == 0
        _, bits = run(157, 38, window(p), stop)
        if op in ("inc", "dec"):
            for q in ([117] if op == "inc" else [129, 117]):
                run(q, 1, bits | 1, lambda q, h: (q, h) == (157, 38))
    kernel = set(I + DEC + [79, 96, 111, 118, 124, 125, 134, 117, 129])
    assert all(projection[q] != victim for q in kernel)
    q = h = 0
    tape = set()
    for _ in range(boot):
        if projection[q] == victim:
            patterns.add(sum(int(h - RADIUS + i in tape) << i for i in range(WIDTH)))
        b = int(h in tape)
        w, d, q = raw[q, b]
        if w:
            tape.add(h)
        else:
            tape.discard(h)
        h += d
    return sorted(patterns)


def verify_rejoin(raw, sites, projection, palette, boot, redirect):
    (victim, target), = redirect.items()
    assert victim == 35 and target in (159, 202)
    observed = contexts(raw, sites, projection, boot, victim)
    assert len(observed) == 7
    evidence = []
    for initial in observed:
        def trace(q, modified):
            h, bits = RADIUS, initial
            for steps in range(61):
                yield (q, h, bits), steps
                if q == 221 or not 0 <= h < WIDTH:
                    return
                b = bits >> h & 1
                w, d, q = palette[q, b]
                if modified and q == victim:
                    q = target
                bits ^= (w ^ b) << h
                h += d

        original = {}
        for config, steps in trace(victim, False):
            if steps:
                original.setdefault(config, steps)
        for config, steps in trace(target, True):
            if config in original:
                evidence.append(dict(window=initial, original_steps=original[config], candidate_steps=steps))
                break
        else:
            raise AssertionError("The two local executions did not rejoin")
    return evidence
