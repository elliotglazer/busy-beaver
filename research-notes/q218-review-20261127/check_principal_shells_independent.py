"""Independent principal-shell domain and capture checks."""
from pathlib import Path
import hashlib,itertools,json,sys
BASE=Path(__file__).resolve().parent.parent
SRC=BASE/"q218-interface-20261127"
sys.path.insert(0,str(SRC))
from principal_shells import principal_heads
from minor_completion import Objects,Closure,frozen_types,substituted
from horn import q
TAGS={"z":"Z","f":"F","s":"S","+":"A","*":"M","e":"E","i":"I"}
def label(d,n,create):
    if n==0:return d.ids[("O",)]
    tag,prior=("L",(n-1)//2) if n%2 else ("R",(n-2)//2)
    p=label(d,prior,create)
    if p is None:return None
    node=(tag,p)
    return d.intern(node) if create else d.ids.get(node)
def ast(d,a,create=False):
    if a[0]=="v":
        x=label(d,a[1],create)
        node=("V",x)
    elif a[0]=="q":
        x=label(d,a[1],create); body=ast(d,a[2],create)
        node=("Q",x,body)
    else:
        node=(TAGS[a[0]],*(ast(d,c,create) for c in a[1:]))
    if None in node:return None
    return d.intern(node) if create else d.ids.get(node)
def fv(t):
    if t[0]=="v":return {t[1]}
    if t[0]=="q":return fv(t[2])-{t[1]}
    return set().union(*(fv(c) for c in t[1:])) if len(t)>1 else set()
def free_for(a,x,t,bound=frozenset()):
    if a[0]=="v":return a[1]!=x or not(bound&fv(t))
    if a[0]=="q":return True if a[1]==x else free_for(a[2],x,t,bound|{a[1]})
    return all(free_for(c,x,t,bound) for c in a[1:])
def sub(a,x,t):
    if a[0]=="v":return t if a[1]==x else a
    if a[0]=="q":return a if a[1]==x else ("q",a[1],sub(a[2],x,t))
    return (a[0],*(sub(c,x,t) for c in a[1:]))

def main():
    legal,illegal,vchecks=0,0,0
    records=[]
    for M in (0,1,3):
        d=Objects()
        matrices=[q.Eq(q.Var(0),q.Var(0)),
                  q.All(0,q.Eq(q.Var(0),q.Var(0))),
                  q.All(1,q.Eq(q.Var(0),q.Var(1))),
                  q.Imp(q.All(1,q.Eq(q.Var(1),q.Var(1))),q.Eq(q.Var(0),q.Z)),
                  q.All(1,q.All(1,q.Eq(q.Var(0),q.Var(1)))),
                  q.Imp(q.Eq(q.Var(0),q.Z),q.All(2,q.Eq(q.Var(0),q.Var(2))))]
        inputs=[(x,a) for x in (0,1,9) for a in matrices]
        shells={ast(d,q.All(x,a),True) for x,a in inputs}
        frozen=list(d.nodes)
        heads,gen,stock=principal_heads(d,shells,M)
        ts=[q.Z,*[q.Var(i) for i in range(M)],*[q.Succ(q.Var(i)) for i in range(M)]]
        ts += [op(q.Var(i),q.Var(j)) for op in (q.Add,q.Mul) for i in range(M) for j in range(M)]
        assert len(stock)==1+2*M+2*M*M
        assert stock=={ast(d,t) for t in ts}
        chart=Closure(d)
        types,free=frozen_types(d.nodes)
        expected_gen=set()
        for x,a in inputs:
            src,aa,xx=ast(d,q.All(x,a)),ast(d,a),label(d,x,False)
            expected_gen.add((aa,src))
            v=ast(d,q.Imp(a,q.All(x,a)))
            assert v in heads
            assert (chart.local(("NF",xx,aa)) is not None)==(x not in fv(a))
            vchecks+=1
            if a[0]=="i":
                target=q.Imp(q.All(x,a),q.Imp(q.All(x,a[1]),q.All(x,a[2])))
                assert ast(d,target) in heads
            for t in ts:
                tt=ast(d,t)
                out=substituted(d,frozen,types,free,xx,tt)[aa]
                if free_for(a,x,t):
                    target=sub(a,x,t); dest=ast(d,target)
                    assert dest is not None and out==dest
                    assert ast(d,q.Imp(q.All(x,a),target)) in heads
                    assert chart.local(("SF",xx,tt,aa,dest)) is not None
                    legal+=1
                else:
                    assert out is None
                    illegal+=1
        assert gen==expected_gen
        assert all(ast(d,a) in heads for a in q.EQ_AXIOMS+q.Q_AXIOMS)
        assert len(heads)<=len(shells)*(len(stock)+2)+13
        records.append({"M":M,"frozen_nodes":len(frozen),"completed_nodes":len(d.nodes),"shells":len(shells),"stock":len(stock),"candidate_heads":len(heads)})
    d=Objects()
    negative=0
    for shells,M in (([d.ids[("F",)]],3),([-1],3),([100],3),([],True),([],-1),([],1.5)):
        try:principal_heads(d,shells,M)
        except (ValueError,TypeError):negative+=1
        else:raise AssertionError("malformed principal input accepted")
    a=len(d.nodes);d.intern(("Q",d.ids[("O",)],a))
    try:principal_heads(d,[a],1)
    except ValueError:negative+=1
    else:raise AssertionError("cyclic principal dictionary accepted")
    result={"status":"PASS","legal_UI_instances":legal,"capturing_UI_instances_rejected":illegal,
            "NF_guard_cases":vchecks,"malformed_inputs_rejected":negative,"domains":records,
            "scope":"finite supplied-principal domain; no uniform shell coverage",
            "sources":{f:hashlib.sha256((SRC/f).read_bytes()).hexdigest()
                       for f in ("principal_shells.py","minor_completion.py","theorem_bank.py")}}
    Path(__file__).with_name("principal-shells-independent.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(result,indent=2))
if __name__=="__main__":main()
