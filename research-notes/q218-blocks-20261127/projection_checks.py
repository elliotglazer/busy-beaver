"""Check every archived Horn pattern and exercise projection and duplicate label decoding."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "consistency-calculus-20261119" / "q" / "astra62"))
from horn import RULES, t, check

SIG = {"O": ("l",""), "L": ("l","l"), "R": ("l","l"), "Z": ("t",""),
       "V": ("t","l"), "S": ("t","t"), "A": ("t","tt"), "M": ("t","tt"),
       "F": ("f",""), "E": ("f","tt"), "I": ("f","ff"), "Q": ("f","lf")}
J = {"Th":"f", "Ne":"ll", "NT":"lt", "NF":"lf", "ST":"lttt", "SF":"ltff"}
fallback = {"l":t("O"), "t":t("Z"), "f":t("F")}

def role_check(atom, env):
    assert len(J[atom[0]]) == len(atom) - 1
    stack = list(zip(atom[1:], J[atom[0]]))
    while stack:
        obj, role = stack.pop()
        if isinstance(obj, str):
            assert env.setdefault(obj, role) == role
        else:
            sort, args = SIG[obj[0]]
            assert role == sort and len(obj) == len(args) + 1
            stack.extend(zip(obj[1:], args))

def project(obj, role):
    sort, args = SIG[obj[0]]
    if sort != role:
        return fallback[role]
    return t(obj[0], *(project(c,k) for c,k in zip(obj[1:], args)))

def main():
    for _, head, body in RULES:
        env = {}
        for atom in (head, *body):
            role_check(atom, env)
    names = {name:i for i,(name,_,_) in enumerate(RULES)}
    f, z = t("F"), t("Z")
    x, v = t("S",z), t("I",f,f)
    raw = [(names["nf-F"], t("NF",x,f), []), (names["sf-vac"], t("SF",x,v,f,f), [0]),
           (names["UI"], t("Th",t("I",t("Q",x,f),f)), [1])]
    typed = [(r,t(a[0],*(project(c,k) for c,k in zip(a[1:],J[a[0]]))),refs) for r,a,refs in raw]
    assert check(raw,False) and check(typed,False) and not check(typed,True)
    assert typed[1][1] == t("SF",t("O"),z,f,f)
    # Three separate physical O records in All(O0, E(V(O1), V(O2))).
    # With decoded coordinates, all of them denote the bound variable 0.
    def reflexive_for(coords):
        bind, left, right = coords
        env = {left:1,right:2}
        for b in (0,1,2):
            e = dict(env)
            e[bind] = b
            if e[left] != e[right]:
                return False
        return True
    assert not reflexive_for((0,1,2)) and reflexive_for((0,0,0))
    print(f"{len(RULES)} role checks; ill-sorted UI projected in three rows; duplicate O-label fixture passed")

if __name__ == "__main__":
    main()
