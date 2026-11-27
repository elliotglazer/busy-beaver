"""One layer of the seven ordinary axiom schemes over a frozen typed object pool."""
from itertools import product
from object_chart import BY_HEAD, Closure, Objects, variables

SIGNATURE = {
    "O": ("l", ""), "L": ("l", "l"), "R": ("l", "l"),
    "Z": ("t", ""), "V": ("t", "l"), "S": ("t", "t"),
    "A": ("t", "tt"), "M": ("t", "tt"),
    "F": ("f", ""), "E": ("f", "tt"), "I": ("f", "ff"), "Q": ("f", "lf"),
}


def complete_axioms(domain):
    """Add subobjects of candidate heads, leaving all side conditions to the chart."""
    domain.intern(("Z",))
    sorts = []
    pools = {"l": [], "t": [], "f": []}
    for i, (tag, *children) in enumerate(domain.nodes):
        kind, signature = SIGNATURE[tag]
        value = kind if all(sorts[j] == t for j, t in zip(children, signature)) else None
        sorts.append(value)
        if value:
            pools[value].append(i)

    def build(pattern, env):
        if isinstance(pattern, str):
            return env[pattern]
        return domain.intern((pattern[0], *(build(p, env) for p in pattern[1:])))

    from object_chart import RULES
    for rule, head, _ in BY_HEAD["Th"]:
        if RULES[rule][0] in {"GEN", "MP"}:
            continue
        names = sorted(variables(head))
        assert set(names) <= {"a", "b", "c", "x"}
        for values in product(*(pools["l" if n == "x" else "f"] for n in names)):
            build(head[1], dict(zip(names, values)))
    return domain


def run_axiom_phase(m):
    """The frozen one-layer scheme extension of the joint dyadic source phase."""
    from horn_blank import reference
    if m < 2 or m & (m - 1):
        raise ValueError("a phase requires a power of two at least two")
    domain = Objects()
    for d in range(m):
        domain.add_word(reference(d, m))
    chart = Closure(complete_axioms(domain)).run()
    return chart, chart.proof(("Th", domain.ids[("F",)]))
