"""Finite exhaustive comparison to original local-row judgments."""
import json
from projection import project, q

def oracle(fields):
    ar = q.Arena(fields)
    ar.parse(0, len(fields), "f")
    terms = {(1,)} | {tuple(fields[a.start:a.end]) for a in ar.nodes if a.kind == "t"}
    for rule in range(9):
        anns = ([[]] if rule not in (4,7,8) else
                [[len(t), *t] for t in terms] if rule == 4 else
                [[i] for i in range(len(q.EQ_TOKENS if rule == 7 else q.Q_TOKENS))])
        for ann in anns:
            body = [rule,len(fields),*fields,len(ann),*ann]
            try:
                q.check_fields([1,len(body),*body], require_refutation=False)
                return True
            except q.Invalid:
                pass
    return False

def main():
    huge=2**129+11
    ts=[q.Z, q.Var(0), q.Var(1), q.Var(huge), q.Succ(q.Var(0))]
    bases=[q.Eq(t,u) for t in ts for u in ts]
    forms=[q.Imp(q.All(0,a),b) for a in bases for b in bases]
    forms += [q.Imp(q.All(0,q.All(1,a)),q.All(1,b)) for a in bases for b in bases]
    forms += [q.Imp(q.All(0,q.All(0,a)),q.All(0,b)) for a in bases for b in bases]
    forms += list(q.EQ_AXIOMS)+list(q.Q_AXIOMS)
    accept=0
    for form in forms:
        fields=q.tokens(form)
        actual=project(fields)
        assert bool(actual)==oracle(fields), fields
        if actual:
            accept+=1
            rule,ann=actual
            assert q.check_fields(q.proof_fields([(rule,form,ann)]),require_refutation=False)
    print(json.dumps(dict(formulas=len(forms),accepted=accept,rejected=len(forms)-accept)))
if __name__=="__main__":
    main()
