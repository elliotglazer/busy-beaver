"""Independent simultaneous-deduction and capped reachable-frame checks."""
from pathlib import Path
import sys,json,random,hashlib
BASE=Path(__file__).resolve().parent.parent
P=BASE/"q218-interface-20261127";sys.path.insert(0,str(P))
from lazy_modal import deduct_many,lazy_phase
from clause_hilbert import Hilbert,R
from minor_completion import Objects,put_tree,obj,q
from live_interface import check_proof
from clause_checks import apply_two

rng=random.Random(2173);cases=0;rows=0
for n in [1,2,3,4,7,12,24]:
    for trial in range(3):
        d=Objects();global_out=Hilbert(d)
        cs=[put_tree(d,obj(q.Eq(q.Var(i+5),q.Z))) for i in range(n)]
        theorem=global_out.ident(cs[0]);tf=global_out.at(theorem)
        local=Hilbert(d);known=[local.assume(a) for a in cs]
        known.append(local.assume(tf))
        for j in range(18):
            r=rng.choice(known);a=local.at(r);b=rng.choice(cs)
            kk=local.emit(R["K"],local.I(a,local.I(b,a)))
            rr=local.mp(kk,r);known.append(rr)
            if j%3==0:known.append(local.mp(rr,known[cs.index(b)]))
        if trial==1:local.assume(cs[n//2])
        context=tuple(cs if trial!=2 else cs+[cs[0]])
        endpoint=local.at(len(local.rows)-1)
        block=deduct_many(local,context)
        rr=global_out.splice(block,{tf:theorem})
        expected=endpoint
        for a in reversed(context):expected=global_out.I(a,expected)
        assert global_out.at(rr)==expected
        assert check_proof(d,global_out.rows[:rr+1],("Th",expected))
        cases+=1;rows+=rr+1
# The new simultaneous transformer must not silently discharge a local GEN.
d=Objects();p=Hilbert(d);a=put_tree(d,obj(q.Eq(q.Var(3),q.Z)));r=p.assume(a)
label=put_tree(d,("O",));p.emit(R["GEN"],d.intern(("Q",label,a)),(r,))
try:deduct_many(p,(a,a,a))
except ValueError:pass
else:raise AssertionError("referenced GEN admitted by propositional deduction")

frame_cases=[]
for n in (4,17,41):
    d=Objects();forms=[q.F]
    for i in range(n):
        a=q.Eq(q.Var(0),q.Var(i+1));forms.extend((a,q.All(0,a)))
    paid={put_tree(d,obj(z))+1 for z in forms}
    for cap in (0,1,n,n+1,n+5):
        out,row,frame,stats=lazy_phase(d,paid,0,cap)
        assert stats["queries"]<=cap
        if cap<n+1:
            assert row is None and frame is None and stats["status"]=="query cap"
        else:
            assert row is None and len(frame[0])==1 and stats["status"]=="frame"
            assert stats["queries"]==n+1
        frame_cases.append(dict(boxes=n,cap=cap,**stats))

d=Objects();u,v=q.Var(11),q.Var(12)
a,b,c=q.Eq(u,v),q.Eq(v,u),q.Eq(q.Succ(v),q.Succ(u))
apply_two(d,q.EQ_AXIOMS[1],u,v);apply_two(d,q.EQ_AXIOMS[3],v,u)
qa,qc=q.All(11,a),q.All(11,c);target=q.Imp(qa,qc)
paid={put_tree(d,obj(z))+1 for z in (q.F,a,b,c,qa,qc,target)}
goal=put_tree(d,obj(target))
out,row,frame,stats=lazy_phase(d,paid,2,30,goal)
assert row is not None and frame is None and out.at(row)==goal
assert check_proof(out.d,out.rows[:row+1],("Th",goal))
assert stats["lemmas"]>=1 and stats["queries"]<=30
for cap in range(stats["queries"]):
    _,r,f,s=lazy_phase(d,paid,2,cap,goal)
    assert s["queries"]<=cap and s["status"]=="query cap" and r is None and f is None
receipt=dict(status="PASS",simultaneous_cases=cases,original_rows_checked=rows,
 local_GEN_rejected=True,cap_cases=frame_cases,conditional_lift=dict(rows=row+1,**stats),
 source_sha256=hashlib.sha256((P/"lazy_modal.py").read_bytes()).hexdigest(),
 scope="supplied proof deduction and explicitly query-capped phase, not uniform ordinary-Q coverage")
print(json.dumps(receipt,indent=2))
if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf8")
