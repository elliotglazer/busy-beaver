"""Independent regression of the finite GEN countermodel family."""
from pathlib import Path
import hashlib,itertools,json,random,sys
BASE=Path(__file__).resolve().parent.parent
SRC=BASE/"q218-interface-20261127"
sys.path.insert(0,str(SRC))
from elimination_models import one_model,family
from elimination_phase import setup,min_degree
from minor_completion import Objects,put_tree,obj,q

def sat(cl,v): return any(v[abs(l)]==(l>0) for l in cl)
def allmodels(cs,k):
    return [dict(zip(range(1,k+1),bits)) for bits in itertools.product((False,True),repeat=k)
            if all(any(bits[abs(l)-1]==(l>0) for l in c) for c in cs)]
def boolean():
    clauses=[tuple(sorted(i*s for i,s in zip((1,2),ss) if s))
             for ss in itertools.product((-1,0,1),repeat=2)]
    trials=0
    for mask in range(1<<len(clauses)):
        cs={c for j,c in enumerate(clauses) if mask>>j&1}
        models=allmodels(cs,2)
        for order in ((1,2),(2,1)):
            for reject in (None,1,2):
                found=one_model(cs,order,reject)
                expect=[v for v in models if reject is None or not v[reject]]
                assert (found is not None)==bool(expect)
                if found is not None:
                    assert all(sat(c,found) for c in cs)
                    assert reject is None or not found[reject]
                trials+=1
    return trials
def families():
    checked=0
    for depth in range(1,5):
        d=Objects()
        a,b=q.Eq(q.Var(5),q.Z),q.Eq(q.Var(6),q.Z)
        forms=[q.F,a,b,q.Imp(a,b),q.Imp(q.F,q.F)]
        x=a
        for j in range(depth):
            x=q.All(5+j,x); forms.append(x)
        selected={put_tree(d,obj(f))+1 for f in forms}
        chart,db,paid,gen=setup(d,selected)
        seed=set(db.index)
        while True:
            models=[dict(zip(sorted(paid),bs)) for bs in itertools.product((False,True),repeat=len(paid))
                    if all(sat(c,dict(zip(sorted(paid),bs))) for c in seed)]
            assert models
            additions={(head,) for body,_,head in gen if all(v[body] for v in models)}
            new=seed|additions
            if new==seed: break
            seed=new
        result=family(d,len(paid),selected)
        assert result is not None
        actual,actualseed=result
        assert set(actualseed)==seed
        assert len(actual)<=len(gen)+1
        assert all(set(v)==paid for v in actual.values())
        assert all(all(sat(c,v) for c in seed) for v in actual.values())
        for body,_,head in gen:
            if (head,) not in seed: assert body in actual and not actual[body][body]
        checked+=1
    return checked
def main():
    result={"status":"PASS","complete_two_atom_CNF_order_query_cases":boolean(),
            "families_checked_against_independent_truth_table_fixedpoint":families(),
            "scope":"finite model recovery and exact GEN stationary family only",
            "sources":{f:hashlib.sha256((SRC/f).read_bytes()).hexdigest()
                       for f in ("elimination_models.py","elimination_phase.py","clause_hilbert.py")}}
    Path(__file__).with_name("elimination-models-independent.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(result,indent=2))
if __name__=="__main__":main()
