"""Independent exact endpoint/capture audit of the shallow ordinary-G normalizer."""
from pathlib import Path
import hashlib,itertools,json,sys,importlib.util
BASE=Path(__file__).resolve().parent.parent
SRC=BASE/"q218-interface-20261127"
sys.path.insert(0,str(SRC))
import shallow_ui_normal as sn
q=sn.q
HIST=Path(__file__).with_name("ordinary-q-historical-verifier-reference.py")
assert hashlib.sha256(HIST.read_bytes()).hexdigest()=="25ad17631deb177a4f53f0c2a6850d8843b66bafb217e2dbfe5d6535b7fb3284"
spec=importlib.util.spec_from_file_location("q_historical_reference",HIST)
old=importlib.util.module_from_spec(spec)
sys.modules[spec.name]=old
spec.loader.exec_module(old)

def nodes(a): return 1+sum(nodes(x) for x in (a[2:] if a[0] in ("q","v") else a[1:]) if isinstance(x,tuple))
def fvterm(t):
    if t[0]=="v":return {t[1]}
    return set().union(*(fvterm(c) for c in t[1:])) if len(t)>1 else set()
def free_for(a,x,t,bound=frozenset()):
    if a[0]=="v": return a[1]!=x or not (bound&fvterm(t))
    if a[0]=="q":
        return True if a[1]==x else free_for(a[2],x,t,bound|{a[1]})
    return all(free_for(c,x,t,bound) for c in a[1:])
def sub(a,x,t):
    if a[0]=="v":return t if a[1]==x else a
    if a[0]=="q":return a if a[1]==x else ("q",a[1],sub(a[2],x,t))
    return (a[0],*(sub(c,x,t) for c in a[1:]))
def rename(a,m):
    if a[0]=="v":return ("v",m[a[1]])
    if a[0]=="q":return ("q",m[a[1]],rename(a[2],m))
    return (a[0],*(rename(c,m) for c in a[1:]))
def shallow(t):
    return t[0] in ("v","z") or (t[0] in ("s","+","*") and all(c[0]=="v" for c in t[1:]))
def equal(a,b):return q.tokens(a)==q.tokens(b)

def verify(rows):
    result,images,mapping,upper=sn.transform(rows)
    q.check_fields(q.proof_fields(result),require_refutation=False)
    fields=q.proof_fields(result)
    old.verify_fields(fields,require_refutation=False,
                     limits=old.Limits(fields=len(fields),field_bits=max(v.bit_length() for v in fields)+1,
                                       depth=256,work=100000000))
    assert len(images)==len(rows)
    assert all(images[j]<images[j+1] for j in range(len(images)-1))
    for j,(_,a,_) in enumerate(rows):assert equal(result[images[j]][1],rename(a,mapping))
    total=sum(nodes(sn.read_ast(ann[1:],"t")) for k,_,ann in rows if k==4)
    assert len(result)<=len(rows)+15*total
    assert upper<=len(mapping)+total
    for k,a,ann in result:
        if k==4:
            t=sn.read_ast(ann[1:],"t")
            assert shallow(t) and free_for(a[1][2],a[1][1],t)
            assert equal(a[2],sub(a[1][2],a[1][1],t))
    return len(result)

def main():
    good,bad,outrows=0,0,0
    mixed=[]
    for x,y,z in ((0,4,9),(4,0,9),((1<<111)+7,4,9)):
        matrices=[
            q.Eq(q.Var(x),q.Var(x)),
            q.All(x,q.Eq(q.Var(x),q.Var(x))),
            q.All(y,q.Eq(q.Var(x),q.Var(y))),
            q.Imp(q.All(y,q.Eq(q.Var(y),q.Var(y))),q.Eq(q.Var(x),q.Z)),
            q.All(z,q.Imp(q.Eq(q.Var(x),q.Var(z)),q.All(x,q.Eq(q.Var(x),q.Var(x))))),
            q.All(y,q.All(y,q.Eq(q.Var(x),q.Var(y))))]
        terms=[q.Z,q.Var(x),q.Var(y),q.Succ(q.Succ(q.Z)),
               q.Add(q.Var(y),q.Mul(q.Var(z),q.Succ(q.Z))),
               q.Mul(q.Add(q.Var(y),q.Var(x)),q.Var(y)),
               q.Add(q.Var((1<<103)+31),q.Z)]
        for a,t in itertools.product(matrices,terms):
            head=q.Imp(q.All(x,a),sub(a,x,t))
            row=(4,head,sn.annotation(t))
            if not free_for(a,x,t):
                try:sn.transform([row])
                except q.Invalid:bad+=1
                else:raise AssertionError("capturing UI accepted")
                continue
            k=q.Imp(head,q.Imp(q.F,head))
            rows=[row,(0,k,[]),(9,q.Imp(q.F,head),[1,0]),
                  (10,q.All(y,q.Imp(q.F,head)),[2,y])]
            outrows+=verify(rows);good+=1
            offset=len(mixed)
            mixed.extend([row,(0,k,[]),(9,q.Imp(q.F,head),[offset+1,offset]),
                          (10,q.All(y,q.Imp(q.F,head)),[offset+2,y])])
    mixedrows=verify(mixed)
    rigid=[(k,a,[j]) for k,seq in ((7,q.EQ_AXIOMS),(8,q.Q_AXIOMS)) for j,a in enumerate(seq)]
    rr,im,mp,_=sn.transform(rigid)
    assert len(rr)==13 and all(equal(a,rr[j][1]) for j,(_,a,_) in enumerate(rigid))
    malformed=[
        [(7,q.EQ_AXIOMS[0],[0]),(10,q.All(6,q.EQ_AXIOMS[0]),[0,5])],
        [(9,q.F,[0,0])],
        [(4,q.Imp(q.All(0,q.Eq(q.Var(0),q.Z)),q.Eq(q.Z,q.Z)),sn.annotation(q.Var(4)))]]
    for rows in malformed:
        try:sn.transform(rows)
        except q.Invalid:bad+=1
        else:raise AssertionError("malformed ordinary proof accepted")
    report={"status":"PASS","legal_UI_MP_GEN_cases":good,"rejected_cases":bad,
            "individual_emitted_rows":outrows,"shared_input_rows":len(mixed),
            "shared_emitted_rows":mixedrows,"rigid_heads_preserved":13,
            "exact_row_bound":"input rows + 15 times total original annotation tree nodes",
            "scope":"ordinary proof normalization only; quantified-shell unary coverage open",
            "sources":{f:hashlib.sha256((SRC/f).read_bytes()).hexdigest()
                       for f in ("shallow_ui_normal.py","normalized_proof.py")},
            "ordinary_checker":hashlib.sha256(Path(q.__file__).read_bytes()).hexdigest(), "historical_checker":hashlib.sha256(HIST.read_bytes()).hexdigest()}
    Path(__file__).with_name("shallow-normalizer-independent.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(report,indent=2))
if __name__=="__main__":main()
