"""Check the literal finite theory against ordinary Q and independently expand its source."""
from pathlib import Path
import sys,json,hashlib,runpy
BASE=Path(__file__).resolve().parent.parent
P=BASE/"q218-baseline-20261127";sys.path.insert(0,str(P))
sys.path.insert(0,str(BASE/"consistency-calculus-20261119/q"))
import ordinary_q_checker as q
ns=runpy.run_path(str(P/"cantor_finite_theory.py"))
defs=ns["g"].defs
data=json.loads((P/"cantor-finite-theory.json").read_text())
counter=0
def expand(n,env=None):
    global counter
    env={} if env is None else env;op=n[0]
    if op=="v":return env.get(n[1],n)
    if op=="c":return n
    if op=="call":
        d=defs[n[1]];return expand(d["body"],dict(zip(d["params"],[expand(a,env) for a in n[2:]])))
    if op in ("all","exists","all_le","ex_le"):
        counter+=1;name="rev_"+str(counter);new=dict(env,**{n[1]:["v",name]})
        if op in("all","exists"):return[op,name,expand(n[2],new)]
        return[op,name,expand(n[2],env),expand(n[3],new)]
    return[op,*[expand(a,env) for a in n[1:]]]
def alpha(n,stack=()):
    op=n[0]
    if op=="v":return("bv",stack[::-1].index(n[1])) if n[1] in stack else("fv",n[1])
    if op=="c":return tuple(n)
    if op in("all","exists"):return(op,alpha(n[2],stack+(n[1],)))
    if op in("all_le","ex_le"):return(op,alpha(n[2],stack),alpha(n[3],stack+(n[1],)))
    return(op,*[alpha(a,stack) for a in n[1:]])
ordcounter=0
def ordinary(n):
    global ordcounter
    op=n[0]
    if op=="c":
        out=["c",0]
        for _ in range(n[1]):out=["S",out]
        return out
    if op=="v":return n
    if op=="<=":
        ordcounter+=1;z="order_review_"+str(ordcounter)
        return["exists",z,["=",["+",ordinary(n[1]),["v",z]],ordinary(n[2])]]
    if op in("all_le","ex_le"):
        guard=ordinary(["<=",["v",n[1]],n[2]])
        return["all" if op=="all_le" else "exists",n[1],["imp" if op=="all_le" else "and",guard,ordinary(n[3])]]
    if op in("all","exists"):return[op,n[1],ordinary(n[2])]
    return[op,*[ordinary(a) for a in n[1:]]]
def core(n,stack=()):
    op=n[0]
    if op in("v","c","S","+","*","="):
        if op=="v":return("v",stack[::-1].index(n[1])) if n[1] in stack else("free",n[1])
        if op=="c":assert n[1]==0;return("z",)
        return({"S":"s","=":"e"}.get(op,op),*[core(a,stack) for a in n[1:]])
    if op=="all":return("q",core(n[2],stack+(n[1],)))
    if op=="exists":return("i",("q",("i",core(n[2],stack+(n[1],)),("f",))),("f",))
    if op=="not":return("i",core(n[1],stack),("f",))
    if op=="imp":return("i",core(n[1],stack),core(n[2],stack))
    raise AssertionError(op)
def qcore(n,stack=()):
    op=n[0]
    if op=="v":return("v",stack[::-1].index(n[1])) if n[1] in stack else("free",n[1])
    if op=="q":return("q",qcore(n[2],stack+(n[1],)))
    return(op,*[qcore(a,stack) for a in n[1:]])
for name,item in data["axioms"].items():
    got=item["ordinary_Q_language"]
    assert alpha(ordinary(expand(item["source_formula"])))==alpha(got),name
expected={qcore(a) for a in q.Q_AXIOMS}
actual={core(data["axioms"]["Q"+str(i)]["ordinary_Q_language"]) for i in range(1,8)}
assert actual==expected
assert set(data["axioms"])=={"Q"+str(i) for i in range(1,8)}|{"CADJ_diagonal","CADJ_complement_adjoin"}
for name,item in data["bounded_proof_auxiliaries"].items():
    assert alpha(expand(ns["aux"][name]["body"]))==alpha(item["body"]),name
receipt=dict(status="PASS",ordinary_Q_axioms_matched=7,independent_axiom_expansions=9,
 independent_auxiliary_expansions=4,auxiliaries_not_added_as_axioms=True,
 sources={n:hashlib.sha256((P/n).read_bytes()).hexdigest() for n in
 ["CANTOR-CADJ-ARITHMETIC.md","cantor_finite_theory.py","cantor-finite-theory.json"]},
 limit="literal formula/axiom audit; induction proofs and interpretation packets not checked")
print(json.dumps(receipt,indent=2))
if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf8")
