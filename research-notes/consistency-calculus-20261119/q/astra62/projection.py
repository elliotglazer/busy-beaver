"""Recover ordinary local axiom annotations from explicit conclusion fields."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import ordinary_q_checker as q


def ui_term(fields):
    arena = q.Arena(fields)
    root = arena.nodes[arena.parse(0, len(fields), "f")]
    if root.tag != "i":
        return None
    left, target = root.children
    binder = arena.nodes[left]
    if binder.tag != "q":
        return None
    pending = [(binder.children[0], target)]
    while pending:
        source, dest = pending.pop()
        a, b = arena.nodes[source], arena.nodes[dest]
        if a.tag == "v" and a.label == binder.label:
            if b.kind != "t":
                return None
            return fields[b.start:b.end]
        if a.tag != b.tag or a.label != b.label:
            return None
        if a.tag == "q" and a.label == binder.label:
            if not arena.same(source, dest):
                return None
        else:
            pending.extend(reversed(tuple(zip(a.children, b.children))))
    return [1]  # Zero


def project(fields):
    for rule in range(9):
        if rule == 4:
            term = ui_term(fields)
            annotations = [] if term is None else [[len(term), *term]]
        elif rule in (7, 8):
            annotations = ([i] for i in range(len(q.EQ_TOKENS if rule == 7 else q.Q_TOKENS)))
        else:
            annotations = [[]]
        for ann in annotations:
            body = [rule, len(fields), *fields, len(ann), *ann]
            try:
                q.check_fields([1, len(body), *body], require_refutation=False)
            except q.Invalid:
                continue
            return rule, ann
    return None
