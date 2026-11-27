"""Emit an explicit arithmetic AST bank for the additive Cantor-list CADJ model.
Every model definition expands to a bounded formula in 0,1,2,+,*,<=.
This does not emit ordinary Q proof packets.
"""
from __future__ import annotations
import hashlib, json
from pathlib import Path

def V(x): return ["v", x]
def C(n): return ["c", n]
def A(x,y): return ["+",x,y]
def M(x,y): return ["*",x,y]
def E(x,y): return ["=",x,y]
def Le(x,y): return ["<=",x,y]
def Lt(x,y): return ["and",Le(x,y),["not",E(x,y)]]
def And(*xs): return ["and",*xs]
def Or(*xs): return ["or",*xs]
def Not(x): return ["not",x]
def Im(x,y): return ["imp",x,y]
def Ex(v,b,f): return ["ex_le",v,b,f]
def All(v,b,f): return ["all_le",v,b,f]
def Call(n,*ts): return ["call",n,*ts]
def B(x): return Or(E(x,C(0)),E(x,C(1)))
def sq(x): return M(x,x)
def H(x):
    y=A(x,C(1))
    return M(C(2),sq(sq(sq(y))))
def Cons(y,b,x,c):
    s=A(A(x,M(C(2),y)),b)
    return A(A(M(s,A(s,C(1))),M(C(2),x)),A(C(2),c))

defs={}
def add(name,params,body):
    defs[name]={"params":params,"body":body}
def vars(*xs): return [V(x) for x in xs]

w,a,d,r,q,s = vars("w","a","d","r","q","s")
add("Digit",["w","a","d","r"],And(Lt(C(0),a),Lt(C(0),d),Lt(r,d),
    Ex("q",w,Ex("s",w,And(E(w,A(M(a,A(M(d,q),r)),s)),Lt(s,a))))))
add("Bit1",["w","a"],And(Lt(C(0),a),
    Ex("q",w,Ex("s",w,And(E(w,A(M(a,A(M(C(2),q),C(1))),s)),Lt(s,a))))))
n,d,q,k=vars("n","d","q","k")
add("Pow2",["n"],And(Lt(C(0),n),All("d",n,
    Im(And(Ex("q",n,E(M(d,q),n)),Ex("k",d,E(d,A(M(C(2),k),C(1))))),E(d,C(1))))))
v,b=vars("v","b")
add("NextPower",["v","b"],And(Call("Pow2",b),Lt(v,b),
    Or(And(E(v,C(0)),E(b,C(1))),And(Lt(C(0),v),Le(b,M(C(2),v))))))
x,c,q=vars("x","c","q")
add("Color",["x","c"],And(B(c),Ex("q",x,E(x,A(M(C(2),q),c)))))
x,c,k,b,t=vars("x","c","k","b","t")
add("Node",["x","c","k","b","t"],And(B(c),B(b),Le(k,x),Le(t,x),E(x,Cons(k,b,t,c))))
w,a,v,d,b,r=vars("w","a","v","d","b","r")
add("Record",["w","a","v","d"],And(Lt(C(0),a),Ex("b",A(w,C(1)),Ex("r",w,
    And(Call("NextPower",v,b),E(d,M(C(2),sq(b))),Call("Digit",w,a,d,r),
        E(A(r,C(1)),A(b,M(M(C(2),b),v))))))))
x,w,m,U,a,v,d,c,k,b,t,d2=vars("x","w","m","U","a","v","d","c","k","b","t","d2")
nxt=M(a,d)
nodecase=Ex("c",C(1),Ex("k",v,Ex("b",C(1),Ex("t",v,Ex("d2",H(x),
    And(Call("Node",v,c,k,b,t),Call("Record",w,nxt,t,d2)))))))
local=Ex("v",x,Ex("d",H(x),And(Call("Record",w,a,v,d),Le(nxt,U),
    Call("Digit",m,a,d,C(1)),
    Or(And(Lt(v,C(2)),E(nxt,U)),
       And(Le(C(2),v),Lt(nxt,U),Call("Bit1",m,nxt),nodecase)))))
add("Trace",["x","w","m","U"],And(
    Le(w,H(x)),Le(m,H(x)),Le(U,H(x)),Call("Pow2",U),Le(U,w),Lt(w,M(C(2),U)),
    Lt(m,U),Call("Bit1",m,C(1)),
    Ex("d",H(x),Call("Record",w,C(1),x,d)),
    All("a",U,Im(And(Call("Pow2",a),Lt(a,U),Call("Bit1",m,a)),local))))
x,w,m,U,a,u,l,v,d,c,t=vars("x","w","m","U","a","u","l","v","d","c","t")
add("Match",["x","w","m","U","a","u","l"],And(B(l),Call("Pow2",a),Lt(a,U),Call("Bit1",m,a),
    Ex("v",x,Ex("d",H(x),Ex("c",C(1),Ex("t",v,
        And(Le(C(2),v),Call("Record",w,a,v,d),Call("Node",v,c,u,l,t))))))))
x,u,l,w,m,U,a,j,b=vars("x","u","l","w","m","U","a","j","b")
none=All("a",U,All("b",C(1),Not(Call("Match",x,w,m,U,a,u,b))))
first=Ex("a",U,And(Call("Match",x,w,m,U,a,u,l),
    All("j",a,Im(Lt(j,a),All("b",C(1),Not(Call("Match",x,w,m,U,j,u,b)))))))
add("Lookup",["x","u","l"],And(B(l),Ex("w",H(x),Ex("m",H(x),Ex("U",H(x),
    And(Call("Trace",x,w,m,U),Or(And(E(l,C(0)),none),first)))))))
x,u,cx,cu,l=vars("x","u","cx","cu","l")
xorone=Or(And(E(cx,cu),E(l,C(1))),And(Not(E(cx,cu)),E(l,C(0))))
add("Rho",["x","u"],Ex("cx",C(1),Ex("cu",C(1),Ex("l",C(1),
    And(Call("Color",x,cx),Call("Color",u,cu),Call("Lookup",x,u,l),xorone)))))

counter=0
def expand(node,env=None):
    global counter
    env={} if env is None else env
    if not isinstance(node,list): return node
    op=node[0]
    if op=="v": return env.get(node[1],node)
    if op=="c": return node
    if op=="call":
        f=defs[node[1]]
        args=[expand(t,env) for t in node[2:]]
        return expand(f["body"],dict(zip(f["params"],args)))
    if op in ("ex_le","all_le"):
        counter+=1
        name="b"+str(counter)
        bound=expand(node[2],env)
        new=dict(env);new[node[1]]=V(name)
        return [op,name,bound,expand(node[3],new)]
    return [op,*[expand(t,env) for t in node[1:]]]

def free(node,bound=frozenset()):
    if not isinstance(node,list): return set()
    if node[0]=="v": return set() if node[1] in bound else {node[1]}
    if node[0]=="c": return set()
    if node[0] in ("ex_le","all_le"):
        return free(node[2],bound)|free(node[3],bound|{node[1]})
    return set().union(*(free(t,bound) for t in node[1:] if isinstance(t,list)))

def check_formula(node):
    if node[0] in ("ex_le","all_le"):
        assert node[1] not in free(node[2])
        check_term(node[2]);check_formula(node[3]);return
    if node[0] in ("=","<="):
        check_term(node[1]);check_term(node[2]);return
    assert node[0] in ("and","or","not","imp"),node[0]
    for c in node[1:]:check_formula(c)
def check_term(t):
    if t[0]=="v":assert isinstance(t[1],str);return
    if t[0]=="c":assert t[1] in (0,1,2);return
    assert t[0] in ("+","*")
    check_term(t[1]);check_term(t[2])
def nodes(x):
    if not isinstance(x,list):return 0
    return 1+sum(nodes(t) for t in x[1:] if isinstance(t,list))
def canonical(t,mp=None):
    mp={} if mp is None else mp
    if t[0]=="v":
        if t[1] not in mp:mp[t[1]]=len(mp)
        return ["v",mp[t[1]]]
    if t[0]=="c":return t
    return [t[0],canonical(t[1],mp),canonical(t[2],mp)]
def collect_terms(n,out):
    op=n[0]
    if op in ("v","c","+","*"):
        out.add(json.dumps(canonical(n),separators=(",",":")))
        if op in ("+","*"):
            collect_terms(n[1],out);collect_terms(n[2],out)
    elif op in ("ex_le","all_le"):
        collect_terms(n[2],out);collect_terms(n[3],out)
    else:
        for t in n[1:]:
            if isinstance(t,list):collect_terms(t,out)

def main():
    expanded={}
    for name,item in defs.items():
        f=expand(item["body"])
        check_formula(f)
        assert free(f)<=set(item["params"]),(name,free(f),item["params"])
        expanded[name]={"params":item["params"],"body":f,"nodes":nodes(f)}
    stock=set()
    for item in expanded.values():collect_terms(item["body"],stock)
    witnesses=[]
    for cx in (0,1):
        for cy in (0,1):
            term=Cons(V("y"),C(cx^cy),V("x"),C(1-cx))
            check_term(term);collect_terms(term,stock)
            witnesses.append({"color_x":cx,"color_y":cy,"term":term})
    bank={"status":"explicit bounded arithmetic definitions; proof packets and Q+ to Q interpretation open",
          "language":["0","1","2","+","*","<="],
          "definitions":defs,"expanded":expanded,"adjunction_witnesses":witnesses,
          "trace_bound":H(V("x")),
          "core_term_stock":[json.loads(s) for s in sorted(stock)],
          "term_stock_scope":"model graphs and witness terms only; excludes pending arithmetic proof/cut/Q-interpretation banks"}
    path=Path(__file__).with_name("cantor-cadj-arithmetic-bank.json")
    path.write_text(json.dumps(bank,indent=2)+"\n",encoding="utf-8")
    report={"status":"passed AST syntax/boundedness/free-variable checks",
            "source_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "bank_sha256":hashlib.sha256(path.read_bytes()).hexdigest(),
            "expanded_node_counts":{k:v["nodes"] for k,v in expanded.items()},
            "core_term_templates":len(stock),
            "limits":bank["status"]}
    Path(__file__).with_name("cantor-cadj-arithmetic-bank-checks.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(report))
if __name__=="__main__":main()
