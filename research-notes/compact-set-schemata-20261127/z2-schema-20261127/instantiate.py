"""Build closed membership-Separation instances on unrestricted formula syntax."""
import json
from pathlib import Path
from itertools import chain

ARITIES={"mem":2,"eq":2,"not":1,"imp":2,"and":2,"iff":2}
def var(n): return ("v",n)
def inspect(t):
    op,*args=t
    if op=="v":
        n,=args
        assert type(n) is int and n>=0
        return {n},{n}
    if op in ("all","ex"):
        n,q=args
        assert q[0]!="v"
        assert type(n) is int and n>=0
        active,used=inspect(q)
        return active-{n},used|{n}
    assert len(args)==ARITIES[op]
    if op in ("eq","mem"):
        assert all(arg[0]=="v" for arg in args)
    else:
        assert all(arg[0]!="v" for arg in args)
    f,u=zip(*(inspect(arg) for arg in args))
    return set(chain(*f)),set(chain(*u))

def separation(q,subject,bound):
    assert q[0]!="v" and subject!=bound and min(subject,bound)>=0
    free,used=inspect(q)
    result=max(used|{subject,bound})+1
    # Original bound variables remain under their own binders, while all
    # original free subject and bound occurrences now receive their binders.
    statement=("all",bound,("ex",result,("all",subject,
        ("iff",("mem",var(subject),var(result)),
         ("and",("mem",var(subject),var(bound)),q)))))
    for p in sorted(free-{subject,bound},reverse=True):
        statement=("all",p,statement)
    assert not inspect(statement)[0]
    return statement

if __name__=="__main__":
    # Quantify over arbitrary set objects and simultaneously use a parameter,
    # the bound, and a shadowing subformula. Force a variable ID above the
    # template's five fixed slots.
    body=("and",("all",42,("imp",("mem",var(0),var(42)),
                                 ("mem",var(18),var(42)))),
          ("and",("mem",var(0),var(1)),("ex",0,("eq",var(0),var(18)))))
    result=separation(body,0,1)
    assert result[:2]==("all",18)
    assert result[2][:2]==("all",1) and result[2][2][:2]==("ex",43)
    assert result[2][2][2][2][2][2]==body
    Path(__file__).with_name("separation-instance.json").write_text(json.dumps(result)+"\n")
    print("closed impredicative instance; free parameter 18 retained, 42 shadow-safe, output 43")
