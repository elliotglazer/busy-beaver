"""Replay new bank substitution bridges with the ordinary Q proof checker."""
from pathlib import Path
import hashlib, importlib.util, json, sys
root=Path(__file__).resolve().parents[1]
lane=root/"q/astra62"
sys.path.insert(0,str(lane))
import bank_search as b
q=b.q
X,Y,Z=q.Var(4),q.Var(5),q.Var(6)
P=q.Eq(q.Add(X,q.Var(0)),q.Add(Y,Z))
K=q.Imp(P,q.Imp(q.F,P))
A=q.All(0,K)
rigid={0,1,2,3}
cases=[
 {4:Y,5:X},
 {4:Y,5:Z,6:X},
 {4:q.Add(Y,X),5:q.Succ(X),6:q.Mul(Y,X)},
 {4:Z,5:Z,6:Z},
 {4:q.Var(1<<80),5:q.Succ(q.Var(1<<80))},
]
records=[]
for env in cases:
    rows=[(0,K,[]),(10,A,[0,0])]
    target=b.replace(A,env)
    end=b.materialize(rows,1,target,rigid)
    fields=q.proof_fields(rows)
    q.check_fields(fields,require_refutation=False)
    assert rows[end][1]==target
    records.append({"rows":len(rows),"fields":len(fields),
                    "bits":q.encode_fields(fields).bit_length()})
for bad in [q.Var(0),q.Add(X,q.Var(0))]:
    target=b.replace(A,{4:bad})
    assert b.match(A,target,rigid) is None
reflex=q.Eq(X,X)
universal=q.EQ_AXIOMS[0]
ui=q.Imp(universal,reflex)
t=q.Add(Y,q.Succ(Y))
desired=q.Eq(t,t)
bank=[universal,ui,reflex,desired]
proof=b.search(bank,desired)
q.check_fields(q.proof_fields(proof),require_refutation=False)
assert b.search(bank,q.F) is None
out={"scope":"finite ordinary-proof bridges and sound theorem-bank fixtures; no full B phase-coverage theorem",
     "quantified_simultaneous_bridges":records,
     "capture_rejections":2,"ordinary_bank_rows":len(proof),
     "theorem_only_bank_did_not_derive_false":True,
     "bank_search_sha256":hashlib.sha256((lane/"bank_search.py").read_bytes()).hexdigest()}
(root/"review/q-bank-independent.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
print(json.dumps(out,indent=2))

