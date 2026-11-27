"""Independent paid-clause checks; portable sibling imports; no claim of blank coverage."""
from pathlib import Path
import hashlib, importlib.util, itertools, json, random, sys
BASE = Path(__file__).resolve().parent.parent
SRC = BASE / "q218-interface-20261127"
sys.path.insert(0, str(SRC))
from elimination_phase import ProofClauses, project, width, min_degree
from clause_saturation import canonical
from clause_hilbert import Hilbert, clause_step
from live_interface import Objects, check_proof

def sat(clause, v):
    return any(v[abs(x)] == (x > 0) for x in clause)

def countermodel(clauses, order, query=None):
    # Independent elimination with reverse reconstruction.
    active = set(clauses)
    steps = []
    for x in order:
        if x == query: continue
        pos = [c for c in active if x in c]
        neg = [c for c in active if -x in c]
        keep = {c for c in active if x not in c and -x not in c}
        for p in pos:
            for n in neg:
                s = set(p) | set(n)
                s.discard(x); s.discard(-x)
                if not any(-l in s for l in s):
                    keep.add(tuple(sorted(s)))
        steps.append((x, pos, neg))
        active = keep
    if () in active: return None
    value = {} if query is None else {query: False}
    if any(not sat(c,value) for c in active): return None
    for x,pos,neg in reversed(steps):
        force_yes = any(not sat(tuple(l for l in c if l != x),value) for c in pos)
        force_no = any(not sat(tuple(l for l in c if l != -x),value) for c in neg)
        assert not (force_yes and force_no)
        value[x] = force_yes
    assert all(sat(c,value) for c in clauses)
    return value

def clause_checks():
    cases = 0
    # Every non-tautological CNF on two atoms, including empty clauses.
    atoms = (1,2)
    cs = [tuple(s*x for x,s in zip(atoms,signs) if s)
          for signs in itertools.product((-1,0,1), repeat=2)]
    cnfs = [tuple(cs[i] for i in range(len(cs)) if mask>>i&1)
            for mask in range(1<<len(cs))]
    rng = random.Random(92031)
    for k in range(3,8):
        for _ in range(10):
            pool = []
            for _ in range(3*k):
                inds = rng.sample(range(1,k+1), rng.randint(0,min(k,4)))
                pool.append(tuple(sorted(x if rng.getrandbits(1) else -x for x in inds)))
            cnfs.append(tuple(pool))
    for clauses in cnfs:
        k = max((abs(x) for c in clauses for x in c),default=2)
        paid = set(range(1,k+1))
        order = tuple(sorted(paid,reverse=True))
        induced = width(paid,clauses,order)
        models = [{j:b[j-1] for j in paid}
                  for b in itertools.product((False,True),repeat=k)
                  if all(sat(c,{j:b[j-1] for j in paid}) for c in clauses)]
        for query in (None,*sorted(paid)):
            db=ProofClauses()
            for cl in clauses: db.add(cl,"fixture")
            empty,unit,peak = project(db,dict(db.index),order,query)
            assert (empty is not None) == (not models)
            if models and query is not None:
                assert (unit is not None) == all(v[query] for v in models)
            found = countermodel(clauses,order,query)
            assert (found is not None) == any(query is None or not v[query] for v in models)
            if found is not None: assert all(sat(c,found) for c in clauses)
            if query is not None:
                shifted = tuple(x for x in order if x != query)+(query,)
                assert width(paid,clauses,shifted) <= induced+1
            assert peak <= induced+2
            cases += 1
    return cases

def templates():
    d=Objects()
    f=d.ids[("F",)]
    # Include syntactic alias cases: F, not F, nested negations, shared I children.
    atoms=[f]
    for i in range(8):
        atoms.append(d.intern(("I",atoms[i//2],atoms[-1])))
    definition_count=0
    for a,b in itertools.product(atoms,repeat=2):
        j=d.intern(("I",a,b)); z=j+1
        for k,raw in enumerate(((-z,-(a+1),b+1),(z,a+1),(z,-(b+1)))):
            cl=canonical(raw,3)
            if cl is None: continue
            out=Hilbert(d)
            p=clause_step(out,cl,"definition",(),(j,k),())
            assert out.at(p)==out.code(cl)
            assert check_proof(d,out.rows[:p+1],("Th",out.code(cl)))
            definition_count+=1
    # Resolution schemas with closed deduction of both assumed premises.
    lit_atoms=[atoms[1]+1,atoms[2]+1,atoms[3]+1]
    cls=[tuple(sorted(s*a for a,s in zip(lit_atoms,ss) if s))
         for ss in itertools.product((-1,0,1),repeat=3)]
    resolution_count=0
    for pos,neg in itertools.product(cls,repeat=2):
        for pivot in lit_atoms:
            if pivot not in pos or -pivot not in neg: continue
            cl=canonical([x for x in pos if x!=pivot]+[x for x in neg if x!=-pivot],3)
            if cl is None: continue
            out=Hilbert(d)
            a,b=out.code(pos),out.code(neg)
            pr,nr=out.assume(a),out.assume(b)
            p=clause_step(out,cl,"resolution",(pr,nr),(pivot,),(pos,neg))
            assert out.at(p)==out.code(cl)
            # Discharge actual assumed source formulas, never add a trusted lemma.
            closed=Hilbert(d,out.rows[:p+1]).discharge(b).discharge(a)
            assert all(r!=-1 for r,_,_ in closed.rows)
            assert check_proof(d,closed.rows,closed.rows[-1][1])
            resolution_count+=1
    return definition_count,resolution_count


def negative_controls():
    from types import SimpleNamespace
    from clause_hilbert import extract
    d=Objects(); f=d.ids[("F",)]; a=len(d.nodes)
    d.intern(("I",a,f))  # Invalid cyclic formula a=(a -> False).
    chart=SimpleNamespace(domain=d,rows=[])
    jobs=[("cyclic dictionary",d,chart,[((-f-1,),"false",(),())],0)]
    d=Objects(); f=d.ids[("F",)]
    good=SimpleNamespace(domain=d,rows=[])
    wrong=SimpleNamespace(domain=Objects(),rows=[])
    row=[((-f-1,),"false",(),())]
    jobs.append(("foreign chart",d,wrong,row,0))
    for end in (None,-1,True,1):
        jobs.append(("invalid endpoint "+repr(end),d,good,row,end))
    receipt=[]
    for label,dd,ch,rr,end in jobs:
        try:
            extract(dd,ch,rr,end)
        except (ValueError,AssertionError,KeyError,IndexError) as exc:
            receipt.append({"case":label,"rejected":True,"reason":str(exc)})
        else:
            raise AssertionError("accepted "+label)
    return receipt


def main():
    comparisons=clause_checks()
    defs,res=templates()
    files=["clause_saturation.py","clause_hilbert.py","elimination_phase.py",
           "seeded_bank.py","theorem_bank.py"]
    receipt={"status":"PASS","all_small_cnfs_and_queries":comparisons,
             "paid_definition_proofs":defs,"resolution_proofs_with_closed_premises":res,
             "independent_reverse_DP_countermodel":True,
             "negative_controls":negative_controls(),
             "scope":"finite source correctness; conditional width coverage only",
             "sources":{x:hashlib.sha256((SRC/x).read_bytes()).hexdigest() for x in files}}
    path=Path(__file__).with_name("clauses-independent.json")
    path.write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(receipt,indent=2))
if __name__=="__main__": main()
