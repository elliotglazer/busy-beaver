"""Independent finite modal closure checks; no claim of uniform Q coverage."""
from pathlib import Path
import sys,itertools,json,hashlib,random
BASE=Path(__file__).resolve().parent.parent
P=BASE/"q218-interface-20261127"
sys.path.insert(0,str(P))
from modal_phase import witness_frame,modal_phase,items
from horn_backdoor import canonical,cover
from minor_completion import Objects,put_tree,obj,q
from horn import num
from live_interface import check_proof
from clause_checks import apply_two
from unpaid_universals import cover_vacuity,row_truth,stationary

def sat(clauses,ids):
    ans=[]
    for bits in itertools.product((False,True),repeat=len(ids)):
        v=dict(zip(ids,bits))
        if all(any(v[abs(a)]==(a>0) for a in cl) for cl in clauses):
            ans.append(v)
    return ans

def ev(d,worlds,edges,root):
    values=[]
    for tag,*kids in d.nodes[:root+1]:
        if tag=="F": z=[False]*len(worlds)
        elif tag=="I":
            a,b=kids
            z=[not x or y for x,y in zip(values[a],values[b])]
        elif tag=="Q":
            x,a=kids
            rel=edges.get(x,[()]*len(worlds))
            z=[all(values[a][j] for j in near) for near in rel]
        elif tag=="E":
            gate=len(values)+1
            z=[v.get(gate,False) for v in worlds]
        else: z=[False]*len(worlds)
        values.append(z)
    return values[root]

rng=random.Random(20261127)
finite=0; unsat_count=0; worlds_total=0; qk=0
for trial in range(48):
    d=Objects()
    atoms=[q.Eq(q.Var(i+5),q.Z) for i in range(2)]
    aa=[put_tree(d,obj(a))+1 for a in atoms]
    x=put_tree(d,num(2)); y=put_tree(d,num(3))
    f=d.ids[("F",)]+1
    imp=d.intern(("I",aa[0]-1,aa[1]-1))+1
    groups={}
    for lab,bodies in ((x,(aa[0],aa[1],imp)),(y,(aa[0],f))):
        groups[lab]=[(d.intern(("Q",lab,a-1))+1,a) for a in bodies]
    paid=set([f,*aa,imp,*[v for xs in groups.values() for v,a in xs]])
    # Exact Boolean definitions; otherwise random ordinary clauses.
    clauses={(-f,),canonical((-imp,-aa[0],aa[1])),canonical((imp,aa[0])),canonical((imp,-aa[1]))}
    ids=sorted(paid)
    for _ in range(trial%5):
        vs=rng.sample(ids,min(len(ids),1+trial%3))
        clauses.add(canonical([j if rng.randrange(2) else -j for j in vs]))
    clauses.discard(None)
    while True:
        models=sat(clauses,ids)
        if not models:
            unsat_count+=1; break
        add=set()
        for lab,boxes,bodies,t,b in items(groups):
            cl=canonical([*(-z for z in boxes),t])
            if cl not in clauses and all(not all(v[a] for a in bodies) or v[b] for v in models):
                add.add(cl)
        if not add: break
        clauses.update(add)
    if not models: continue
    seeds={cl:None for cl in clauses}
    worlds,edges=witness_frame(seeds,paid,cover(seeds),groups)
    assert worlds and all(all(any(v[abs(a)]==(a>0) for a in cl) for cl in clauses) for v in worlds)
    for node in paid:
        assert ev(d,worlds,edges,node-1)==[v[node] for v in worlds]
    # All realized box types, including types in the newly generated worlds, have all necessary successors.
    for lab,pairs in groups.items():
        for i,v in enumerate(worlds):
            for box,a in pairs:
                assert v[box]==all(worlds[j][a] for j in edges[lab][i])
    forms=[atoms[0],atoms[1],q.F,q.All(99,atoms[0]),q.Imp(atoms[0],atoms[1])]
    for lab in (2,3,99):
        for a,b in itertools.product(forms,repeat=2):
            form=q.Imp(q.All(lab,q.Imp(a,b)),q.Imp(q.All(lab,a),q.All(lab,b)))
            root=put_tree(d,obj(form))
            assert all(ev(d,worlds,edges,root)); qk+=1
        for a in forms:
            r=put_tree(d,obj(a))
            if all(ev(d,worlds,edges,r)):
                assert all(ev(d,worlds,edges,put_tree(d,obj(q.All(lab,a)))))
    finite+=1; worlds_total+=len(worlds)

# Independently constructed source proof and quantified conditional lift.
d=Objects()
u,v=q.Var(11),q.Var(12)
a,b=q.Eq(u,v),q.Eq(v,u)
apply_two(d,q.EQ_AXIOMS[1],u,v)
qa,qb=q.All(11,a),q.All(11,b)
target=q.Imp(qa,qb)
paid={put_tree(d,obj(z))+1 for z in (q.F,a,b,qa,qb,target)}
goal=put_tree(d,obj(target))
out,row,frame,stats=modal_phase(d,paid,2,2,goal)
assert row is not None and frame is None and out.at(row)==goal
assert check_proof(out.d,out.rows[:row+1],("Th",goal))

# Default-true unpaid universals: exact source rules, and side-condition boundary.
d0=Objects()
a0=q.Eq(q.Var(7),q.Z); qa0=q.All(0,a0); qf0=q.All(0,q.F)
paid0={put_tree(d0,obj(z))+1 for z in (q.F,a0,qa0,qf0)}
cover_vacuity(d0,paid0)
family,seeds,bk=stationary(d0,paid0,0)
models=list(family.values())
base=q.Imp(q.F,q.Eq(q.Var(19),q.Var(23)))
rows=[(3,base,[]),(10,q.All(12,base),[0,12]),(6,q.Imp(a0,qa0),[]),(6,q.Imp(base,q.All(13,base)),[])]
assert all(all(z) for z in row_truth(d0,paid0,models,rows))
bad=q.Imp(q.All(17,q.F),q.F)
assert not all(row_truth(d0,paid0,models,[(4,bad,[1,1])])[0])

# A modal frame need not validate V, even with NF(x,A).
dm=Objects(); ar=put_tree(dm,obj(q.Eq(q.Var(7),q.Z)))
xr=put_tree(dm,num(0))
rr=put_tree(dm,obj(q.Imp(q.Eq(q.Var(7),q.Z),q.All(0,q.Eq(q.Var(7),q.Z)))))
assert ev(dm,[{ar+1:True},{ar+1:False}],{xr:[(1,),(1,)]},rr)==[False,True]

rejects=0
for badpaid in ({d0.ids[("F",)]+1,put_tree(d0,obj(qa0))+1},{put_tree(d0,obj(a0))+1}):
    try: cover_vacuity(d0,badpaid)
    except ValueError: rejects+=1
    else: raise AssertionError("incomplete paid closure accepted")
broken=Objects();broken.nodes.append(("I",2,1));broken.ids[("I",2,1)]=2
try: modal_phase(broken,{2,3},4,4)
except (ValueError,AssertionError): rejects+=1
else: raise AssertionError("cyclic dictionary accepted")
assert rejects==3
sources={name:hashlib.sha256((P/name).read_bytes()).hexdigest() for name in
         ["modal_phase.py","MODAL-FRAME-COVERAGE.md","unpaid_universals.py","horn_backdoor.py"]}
receipt=dict(status="PASS",stationary_random_CNF_cases=finite,inconsistent_closures=unsat_count,
 worlds_checked=worlds_total,arbitrary_QK_checks=qk,
 actual_quantified_lift_rows=row+1,lift_stats=stats,malformed_rejections=rejects,
 default_true_GEN_V_rows=4,uncovered_UI_and_modal_V_fail_as_required=True,sources=sources,
 scope="conditional finite modal and default-true phases; no unary coverage")
print(json.dumps(receipt,indent=2))
if len(sys.argv)>1: Path(sys.argv[1]).write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf8")
