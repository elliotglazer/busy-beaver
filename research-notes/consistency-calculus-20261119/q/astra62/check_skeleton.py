import io,json,contextlib
import check_horn as fixtures
from horn_translate import BY_NAME,compile_rows,extract,q,check
from skeleton import rebuild,erase,BadSkeleton,Th,F
from pathlib import Path

def size(t):
    return 1+sum(size(c) for c in t[1:])

def must_fail(s,budget,target,msg):
    try:rebuild(s,budget,target)
    except BadSkeleton as e:assert str(e)==msg,(e,msg)
    else:raise AssertionError(msg)

certs=[]
def capture(source):
    c=compile_rows(source);certs.append(c);return c
fixtures.compile_rows=capture
with contextlib.redirect_stdout(io.StringIO()):fixtures.test()
old=new=0;models=0;rules=set()
for c in certs:
    s=erase(c);budget=sum(size(t) for _,t,_ in c)
    for target in (None,c[-1][1]):
        z=rebuild(s,budget,target)
        assert check(z,False)
        q.check_fields(q.proof_fields(extract(z)),require_refutation=False)
        assert target is None or z[-1][1]==target
        total=sum(size(t) for _,t,_ in z)
        assert total<=budget
        old+=budget;new+=total;models+=1
    rules.update(r for r,_ in s)
    try:rebuild(s,budget,Th(F))
    except BadSkeleton:pass
    else:raise AssertionError("false refutation")
K,MP,GEN=(BY_NAME[x] for x in ("K","MP","GEN"))
must_fail([(K,()),(MP,(0,0))],100,None,"occurs check")
must_fail([(K,())],100,Th(F),"constructor clash")
must_fail([(GEN,(0,))],100,None,"back reference")
deep=[(K,())]+[(GEN,(i,)) for i in range(256)]
z=rebuild(deep,100000,None)
assert check(z,False)
# DAGs with perfect duplicated implication trees force exponential output.
exp=[(BY_NAME["nf-F"],())]+[(BY_NAME["nf-I"],(i,i)) for i in range(200)]
must_fail(exp,1000000,None,"expansion budget")
r={"ordinary_prefixes":len(certs),"ground_rebuilds":models,"clause_ids":len(rules),"source_nodes":old,"rebuilt_nodes":new,"deep_GEN":256,"exponential_nf_I":200,"expansion_cap":1000000}
print(json.dumps(r))
(Path(__file__).parent/"skeleton-check.json").write_text(json.dumps(r,indent=2)+"\n")
