"""One coded source phase for the proposed blank dyadic driver."""
from live_interface import replay, search
from object_phase import compare_erased


def phase(n, c, verification_budget):
    if n < 1 or n & (n - 1) or c < 1:
        raise ValueError("positive dyadic n and positive fixed c are required")
    cap = c * (n + 1).bit_length()  # ceil(log2(n+2))
    path, visited = search(cap)
    if path is None:
        return None, visited
    domain, proof, _ = replay(path)
    if not proof or proof[-1][1] != ("Th", domain.ids[("F",)]):
        raise AssertionError("replay has wrong terminal")
    success, _ = compare_erased(proof, True, verification_budget)
    if not success:
        raise AssertionError("original terminal comparator rejected a live path")
    return [(rid, refs) for rid, _, refs in proof], visited
