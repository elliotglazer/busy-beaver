"""Independent lexical/GEN/UI checks against the unchanged ordinary G checker."""
from pathlib import Path
import sys, json, hashlib, random
BASE=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(BASE/"q218-interface-20261127"))
import normalized_proof as candidate
q=candidate.q

def fv(a, scope=frozenset()):
    if a[0]=="v": return set() if a[1] in scope else {a[1]}
    if a[0]=="q": return fv(a[2],scope|{a[1]})
    out=set()
    for c in a[1:]: out|=fv(c,scope)
    return out

def subst(a,x,t):
    tag=a[0]
    if tag=="v": return t if a[1]==x else a
    if tag=="q":
        y,body=a[1:]
        if y==x: return a
        if x in fv(body) and y in fv(t): raise ValueError("capture")
        return q.All(y,subst(body,x,t))
    return (tag,*(subst(c,x,t) for c in a[1:]))

def reference(a,r,scope=frozenset()):
    tag=a[0]
    if tag=="v":
        i=r[a[1]]
        return q.Var((i if i<4 else 2*i+2) if a[1] in scope else 8*i+7)
    if tag=="q":
        i=r[a[1]]
        return q.All(i if i<4 else 2*i+2,reference(a[2],r,scope|{a[1]}))
    return (tag,*(reference(c,r,scope) for c in a[1:]))

def annotation(t):
    ts=q.tokens(t)
    return [len(ts),*ts]

def checked(rows):
    out,images,r=candidate.transform(rows)
    assert len(out)<=4*len(rows)
    assert len(images)==len(rows)
    for i,(_,a,_) in enumerate(rows):
        assert out[images[i]][1]==reference(a,r)
    assert all(r[i]==i for i in range(4))
    keys=list(r.values())
    eb={j if j<4 else 2*j+2 for j in keys}
    fo={8*j+7 for j in keys}
    assert len(eb)==len(keys)==len(fo) and eb.isdisjoint(fo)
    q.check_fields(q.proof_fields(out),require_refutation=False)
    return out,images,r

rigid=[(rid,a,[j]) for rid,heads in ((7,q.EQ_AXIOMS),(8,q.Q_AXIOMS)) for j,a in enumerate(heads)]
out,images,r=checked(rigid)
assert [out[i][1] for i in images]==[a for _,a,_ in rigid]

x=1<<103
a=q.Imp(q.Eq(q.Var(x),q.Z),q.All(x,q.Eq(q.Var(x),q.Var(x))))
b=q.Eq(q.Var(19),q.Z)
k=q.Imp(a,q.Imp(b,a))
rows=[(0,k,[]),(10,q.All(x,k),[0,x])]
out,images,r=checked(rows)
assert len(out)==5
repair=out[2]
assert repair[0]==4 and repair[1][1][1]==8*r[x]+7
assert repair[2]==annotation(q.Var(2*r[x]+2))
# Repair term belongs to bound namespace, so a blanket one-direction claim is false.
exception={"input_gen_label_bits":x.bit_length(),"mapped_bound":2*r[x]+2,
           "repair_binder":8*r[x]+7,"repair_term":2*r[x]+2}

rng=random.Random(270011)
labs=[0,1,2,3,7,19,1<<103]
def term(d):
    if d==0 or rng.randrange(3)==0:
        return q.Z if rng.randrange(4)==0 else q.Var(rng.choice(labs))
    op=rng.randrange(3)
    return q.Succ(term(d-1)) if op==0 else (q.Add if op==1 else q.Mul)(term(d-1),term(d-1))
def formula(d):
    if d==0: return q.F if rng.randrange(8)==0 else q.Eq(term(2),term(2))
    op=rng.randrange(3)
    if op==0: return q.All(rng.choice(labs),formula(d-1))
    if op==1: return q.Imp(formula(d-1),formula(d-1))
    return q.Eq(term(2),term(2))
accepted=0
rejected_capture=0
max_rows=0
for case in range(300):
    a=formula(3)
    x=rng.choice(labs)
    t=term(2)
    try: d=subst(a,x,t)
    except ValueError:
        rejected_capture+=1
        continue
    ui=q.Imp(q.All(x,a),d)
    g=rng.choice(labs)
    proof=[(4,ui,annotation(t)),(10,q.All(g,ui),[0,g])]
    oo,ii,rr=checked(proof)
    accepted+=1
    max_rows=max(max_rows,len(oo))

controls=[]
def rejected(name,rows):
    try: candidate.transform(rows)
    except (AssertionError,ValueError,IndexError,KeyError):
        controls.append(name); return
    raise AssertionError("accepted bad source: "+name)
unsafe=q.All(1,q.Eq(q.Var(0),q.Var(1)))
rejected("capture in original UI",[(4,q.Imp(q.All(0,unsafe),q.All(1,q.Eq(q.Var(1),q.Var(1)))),annotation(q.Var(1)))])
rejected("forward source MP",[(9,q.F,[0,0])])
# Corrupt the annotation of the valid exceptional GEN repair, preserving its formula.
bad=[(rid,a,list(ann)) for rid,a,ann in out]
bad[2]=(4,bad[2][1],annotation(q.Z))
try: q.check_fields(q.proof_fields(bad),require_refutation=False)
except (AssertionError,ValueError,IndexError,KeyError): controls.append("wrong GEN-repair UI annotation")
else: raise AssertionError("bad GEN repair accepted")

report={"status":"PASS","original_fixed_axioms":len(rigid),
        "random_legal_UI_GEN_proofs":accepted,"independently_rejected_capture_inputs":rejected_capture,
        "random_max_output_rows":max_rows,"exceptional_GEN_UI":exception,"negative_controls":controls,
        "normalizer_sha256":hashlib.sha256((BASE/"q218-interface-20261127/normalized_proof.py").read_bytes()).hexdigest(),
        "scope":"ordinary proof validity and exact normalization; no local-width or whole-refutation coverage claim"}
dest=BASE/"q218-review-20261127/normalizer-independent.json"
dest.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
print(json.dumps(report))
