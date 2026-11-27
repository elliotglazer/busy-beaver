"""Independent Boolean and original-proof checks for Horn backdoor projection."""
from pathlib import Path
import hashlib,itertools,json,random,sys
BASE=Path(__file__).resolve().parent.parent
SRC=BASE/"q218-interface-20261127"
sys.path.insert(0,str(SRC))
from horn_backdoor import cover,branch,query,chain
from clause_hilbert import Hilbert
from live_interface import Objects,check_proof
def sat(cl,v):return any(v[abs(l)]==(l>0) for l in cl)

def comparisons():
    lits=(1,2)
    universe=[tuple(sorted(i*s for i,s in zip(lits,ss) if s))
              for ss in itertools.product((-1,0,1),repeat=2)]
    count=0
    for mask in range(1<<len(universe)):
        cs={c for j,c in enumerate(universe) if mask>>j&1}
        back=cover(cs)
        assert all(sum(x>0 and x not in back for x in c)<=1 for c in cs)
        optimum=next(k for k in range(3) if any(all(sum(x>0 and x not in chosen for x in c)<=1 for c in cs)
                        for chosen in itertools.combinations(lits,k)))
        assert len(back)<=2*optimum
        for wanted in (None,1,2):
            exists=False
            for bits in itertools.product((False,True),repeat=len(back)):
                ini=[] if wanted is None else [-wanted]
                ini += [j if bit else -j for j,bit in zip(back,bits)]
                model,hist,conflict=branch(cs,set(lits),ini)
                if model is not None:
                    assert conflict is None and all(sat(c,model) for c in cs)
                    assert wanted is None or not model[wanted]
                    exists=True
                else:
                    assert conflict is not None
            oracle=any(all(sat(c,dict(zip(lits,bs))) for c in cs) and
                       (wanted is None or not dict(zip(lits,bs))[wanted])
                       for bs in itertools.product((False,True),repeat=2))
            assert exists==oracle
            count+=1
    return count

def proof_checks():
    rng=random.Random(7311); total=0
    for trial in range(36):
        d=Objects()
        z=d.intern(("Z",)); sz=d.intern(("S",z))
        a=d.intern(("E",z,z)); b=d.intern(("E",z,sz))
        # Including A and not-A as separate paid atoms tests exact syntax collisions.
        c=d.intern(("I",a,d.ids[("F",)]))
        atoms=[a+1,b+1,c+1]
        clauses=set()
        for _ in range(3):
            chosen=rng.sample(atoms,rng.randint(1,3))
            clauses.add(tuple(sorted(j if rng.getrandbits(1) else -j for j in chosen)))
        if trial%2==0:
            clauses.update(((atoms[0],),(-atoms[0],)))
        for wanted in (None,*atoms):
            out=Hilbert(d)
            seeds={}
            for cl in sorted(clauses):
                root=out.assume(out.code(cl))
                seeds[cl]=(root,tuple(out.complement(l) for l in cl),out.f)
            hypotheses=list(dict.fromkeys(out.at(r) for r,_,_ in seeds.values()))
            row,model=query(out,seeds,set(atoms),cover(seeds),wanted)
            oracle=[dict(zip(atoms,bs)) for bs in itertools.product((False,True),repeat=3)
                    if all(sat(cl,dict(zip(atoms,bs))) for cl in clauses)
                    and (wanted is None or not dict(zip(atoms,bs))[wanted])]
            assert (model is not None)==bool(oracle)
            if row is not None:
                assert out.at(row)==(out.f if wanted is None else wanted-1)
                closed=Hilbert(d,out.rows[:row+1])
                for h in reversed(hypotheses):closed=closed.discharge(h)
                assert all(r!=-1 for r,_,_ in closed.rows)
                assert check_proof(d,closed.rows,closed.rows[-1][1])
                total+=1
    return total

def main():
    report={"status":"PASS","complete_two_atom_CNF_query_cases":comparisons(),
            "original_proofs_after_discharge":proof_checks(),
            "scope":"finite Horn projection and proof printing, not uniform Q coverage",
            "sources":{f:hashlib.sha256((SRC/f).read_bytes()).hexdigest()
                       for f in ("horn_backdoor.py","clause_hilbert.py","elimination_phase.py")}}
    Path(__file__).with_name("horn-backdoor-independent.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(report,indent=2))
if __name__=="__main__":main()
