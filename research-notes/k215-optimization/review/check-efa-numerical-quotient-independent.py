from pathlib import Path
import hashlib, json, itertools, datetime
ROOT=Path(r"C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization")
manifest_path=ROOT/"lanes/efa-lean/numerical-quotient-delta-source-proof.json"
m=json.loads(manifest_path.read_text(encoding="utf-8-sig"))
sha=lambda p: hashlib.file_digest(p.open("rb"),"sha256").hexdigest()
assert sha(ROOT/m["proof"]["path"])=="b51a635c1956793a4b2d327f496da598af8fdc22055e4b12ad530318157ffcad"
assert sha(manifest_path)=="c5e9e3d2fbc7ed993e34a530fa3440dae8a941de3d262d2d80defb384bdd17ef"
checked=[]
for path,pin in m["pins"].items():
    assert sha(ROOT/path)==pin, path
    checked.append(path)
for c in m["retained_certificates"]:
    assert sha(ROOT/c["certificate"])==c["sha256"]
    assert sha(ROOT/c["receipt"])==c["receipt_sha256"]
    rr=json.loads((ROOT/c["receipt"]).read_text(encoding="utf-8-sig"))
    assert rr["status"]=="PASS_INDEPENDENT_FROZEN_SCHEMA_REPLAY"
    assert rr["extra_axioms"]==[]
    assert set(c["exact_endpoints"])<=set(rr["exact_endpoints"])
    assert rr.get("stored_sha256",rr["certificate_sha256"])==c["sha256"]
    checked.extend([c["certificate"],c["receipt"]])
C=lambda x,y:["C",x,y]
P=lambda x,y:["P",x,y]
layouts={
 "QREF":(["I"],"a",["a"]),
 "QSYM":(["L",C("L","R")],P("a",P("b",0)),["a","b"]),
 "QSUC":(["L",C("L","R")],P("a",P("b",0)),["a","b"]),
 "QTRANS":(["L",C("L","R"),C("R","R")],P("a",P("b","c")),["a","b","c"]),
 "QADD1":(["L",C("L","R"),C("R","R")],P("a",P("b","c")),["a","b","c"]),
 "QMUL1":(["L",C("L","R"),C("R","R")],P("a",P("b","c")),["a","b","c"]),
 "QSUB1":(["L",C("L","R"),C("R","R")],P("a",P("b","c")),["a","b","c"]),
 "QSUB2":(["L",C("L","R"),C("R","R")],P("a",P("b","c")),["a","b","c"]),
 "QADD2":(["L",C("L","R"),C("L",C("R","R")),C("R",C("R","R"))],P("a",P("b",P("c","d"))),["a","b","c","d"]),
 "QEXP":(["L",C("L","R")],P("a",P("b",0)),["a","b"]),
 "MCOMM":(["L","R"],P("a","b"),["a","b"]),
 "QN":(["L","R"],P("a","b"),["a","b"])
}
def app(f,x):
    if f=="I":return x
    if isinstance(f,list) and f[0]=="C":return app(f[1],app(f[2],x))
    if f in ("L","R") and isinstance(x,list) and x[0]=="P":return x[1 if f=="L" else 2]
    return ["apply",f,x]
seen=set()
for row in m["coordinate_specialization"]["per_endpoint_table"]:
    for name in row["endpoints"]:
        coords,arg,out=layouts[name]
        assert [row["coordinate_terms"],row["tuple"],row["symbolic_reduction"]]==[coords,arg,out],name
        assert [app(f,arg) for f in coords]==out,name
        seen.add(name)
assert seen==set(layouts)
assert app(C("L","R"),P("a","b"))!= "b"
imp=lambda p,q:not p or q
tables={}
for name,n,pred in [
 ("transitivity_nested_and_normalization",3,lambda p,q,r:(p and(q and not r))==((p and q) and not r)),
 ("Boolean_reflection",2,lambda p,q:((not(p and not q))and(not(q and not p)))==((p and q)or(not p and not q))),
 ("binary_guard_composition",5,lambda p,q,x,y,r:imp(imp(p,x)and imp(q,y)and imp(x and y,r),imp(p and q,r))),
 ("same_guard_biimplication",3,lambda g,p,q:imp(imp(g,imp(p,q))and imp(g,imp(q,p)),imp(g,p==q))),
 ("implication_output_congruence",4,lambda p,q,r,s:imp((p==r)and(q==s),imp(p,q)==imp(r,s)))
]:
    assignments=list(itertools.product([False,True],repeat=n))
    assert all(pred(*x) for x in assignments),name
    tables[name]=len(assignments)
# Guard direction and coordinate padding errors are both observable.
assert any(not imp(imp(p,x)and imp(q,y)and imp(x and y,r),imp(p or q,r))
           for p,q,x,y,r in itertools.product([False,True],repeat=5))
result={"utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
 "status":"PASS_CONVENTIONAL_LOCAL_SOURCE_REVIEW",
 "source_sha256":m["proof"]["sha256"],"manifest_sha256":sha(manifest_path),
 "checked_file_pins":len(checked),"coordinate_endpoints":len(seen),
 "boolean_tables":tables,"negative_controls":2,
 "prior_finite_certificates_retained":5,"new_large_certificate_replay":False,
 "new_Lean_proof":False,"full_EFA_model":False,"frozen_endpoints_advanced":False,
 "remaining":["bounded-quantifier truth","unary-EA axioms and bounded induction",
 "binary-power same-carrier expansion","Lean implementation and endpoint audit"]}
out=ROOT/"review/efa-numerical-quotient-independent-check.json"
out.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
print(json.dumps(result))

