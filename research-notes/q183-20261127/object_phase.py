"""Finite joint-dictionary phases with the archived uncapped skeleton verifier."""
from functools import lru_cache
from object_chart import run_phase
from skeleton_qil import HERE, Program, deserialize, wire


@lru_cache(maxsize=1)
def original_verifier():
    return Program(deserialize((HERE / "uncapped-blank.qilb").read_bytes(), 25573))


def compare_erased(rows, terminal, budget):
    # The bounded fixture runner takes an explicit budget and reports exhaustion as an error.
    skeleton = [(rule, refs) for rule, _, refs in rows]
    result, stats = original_verifier().run("verify", [wire(skeleton), int(terminal)], limit=budget)
    return result == 1, stats["expression_steps"]


def accept_phase(m, budget):
    chart, proof = run_phase(m)
    if proof is None:
        return None
    accepted, _ = compare_erased(proof, True, budget)
    if not accepted:
        raise AssertionError("the original terminal comparator rejected a chart-derived skeleton")
    return [(rule, refs) for rule, _, refs in proof]
