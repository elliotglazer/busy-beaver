from skeleton_qil import *
import check_horn as fixtures
from contextlib import redirect_stdout
from io import StringIO
collected=[]
def capture(s):
    c=compile_rows(s); collected.append(c);return c
fixtures.compile_rows=capture
with redirect_stdout(StringIO()):fixtures.test()
r=json.loads((HERE/"skeleton-qil-receipt.json").read_bytes())
buf=(HERE/"skeleton-blank.qilb").read_bytes()
rt=Program(deserialize(buf,r["skeleton-blank"]["bits"]))
missing=set(range(len(RULES))); tests=[]
while missing:
    c=max(collected,key=lambda rows:len(missing&set(x[0] for x in rows))/(1+len(rows)/20))
    hit=set(x[0] for x in c)&missing
    assert hit
    missing-=hit;tests.append(c)
maximum=0;bits=[]
def nodes(t):return 1+sum(nodes(a) for a in t[1:])
for c in tests:
    s=erase(c);sk=wire(s);cap=sum(nodes(t) for _,t,_ in c)
    rebuilt=rebuild(s,cap,None);need=sum(nodes(t) for _,t,_ in rebuilt)
    for n,want in [(need,1),(need-1,0)]:
        z,data=rt.run("verify",[sk,0,n],limit=10000000)
        assert z==want
        maximum=max(maximum,data["expression_steps"])
    bits.append((sk.bit_length(),cap))
r["clause_coverage"]={"clauses":len(RULES),"selected_prefixes":len(tests),"exact_boundary_checks":2*len(tests),"max_vm_steps":maximum}
for m in (2,4,8,16):
    for d in range(m):
        p,_=rt.run("generate",[d,m],limit=100000)
        assert rt.run("verify",[p,1,m],limit=100000)[0]==0
r["explicit_prefix_descriptors"]=30
print(r["clause_coverage"])
(HERE/"skeleton-qil-receipt.json").write_text(json.dumps(r,indent=2)+"\n")
