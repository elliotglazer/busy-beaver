"""Source-bound finite domain recipe for Q+ in Q (Nelson ch.6).
Emits acyclic macro ASTs and source obligation map, not ordinary proof rows.
"""
import hashlib,json
from pathlib import Path
def V(x):return ["v",x]
def Z():return ["0"]
def S(x):return ["S",x]
def A(x,y):return ["+",x,y]
def M(x,y):return ["*",x,y]
def E(x,y):return ["=",x,y]
def And(*xs):return ["and",*xs]
def Im(x,y):return ["imp",x,y]
def All(x,f):return ["all",x,f]
def Call(n,*args):return ["call",n,*args]
def close(vs,f):
    for v in reversed(vs):f=All(v,f)
    return f
defs={}
def add(name,params,f):defs[name]={"params":params,"body":f}
x,y,z=V("x"),V("y"),V("z")
add("alpha",["z"],close(["x","y"],E(A(A(x,y),z),A(x,A(y,z)))))
add("beta",["z"],close(["x","y"],Im(Call("alpha",x),E(M(x,A(y,z)),A(M(x,y),M(x,z))))))
add("gamma",["z"],close(["x","y"],Im(And(Call("alpha",x),Call("beta",y)),E(M(M(x,y),z),M(x,M(y,z))))))
add("delta",["z"],All("y",Im(E(A(Z(),y),z),E(y,z))))
targets=[
 ("addition_associative","z",["x","y"],E(A(A(x,y),z),A(x,A(y,z))),[]),
 ("left_distributive","z",["x","y"],E(M(x,A(y,z)),A(M(x,y),M(x,z))),[1]),
 ("multiplication_associative","z",["x","y"],E(M(M(x,y),z),M(x,M(y,z))),[1,2]),
 ("left_zero_addition","x",[],E(A(Z(),x),x),[]),
 ("left_successor_addition","x",["y"],E(A(S(y),x),S(A(y,x))),[]),
 ("addition_commutative","y",["x"],E(A(x,y),A(y,x)),[4,5]),
 ("left_zero_multiplication","x",[],E(M(Z(),x),Z()),[]),
 ("left_successor_multiplication","y",["x"],E(M(S(x),y),A(M(x,y),y)),[1,6]),
 ("multiplication_commutative","x",["y"],E(M(x,y),M(y,x)),[7,8])
]
serial=0
def expand(f,env=None):
    global serial
    env={} if env is None else env
    op=f[0]
    if op=="v":return env.get(f[1],f)
    if op=="0":return f
    if op=="call":
        if f[1].startswith("D"):
            return [op,f[1],*[expand(t,env) for t in f[2:]]]
        rec=defs[f[1]]
        args=[expand(t,env) for t in f[2:]]
        return expand(rec["body"],dict(zip(rec["params"],args)))
    if op=="all":
        serial+=1;name="q"+str(serial)
        inner=dict(env);inner[f[1]]=V(name)
        return All(name,expand(f[2],inner))
    return [op,*[expand(t,env) for t in f[1:]]]
def rel(f,D):
    op=f[0]
    if op=="all":return All(f[1],Im(Call(D,V(f[1])),rel(f[2],D)))
    if op in ("=","v","0","S","+","*","call"):return f
    return [op,*[rel(c,D) for c in f[1:]]]
def free(f,bound=frozenset()):
    op=f[0]
    if op=="v":return set() if f[1] in bound else {f[1]}
    if op=="0":return set()
    if op=="all":return free(f[2],bound|{f[1]})
    return set().union(*(free(t,bound) for t in f[(2 if op=="call" else 1):]))
def calls(f):
    out=set()
    if f[0]=="call":out.add(f[1])
    for c in f[1:]:
        if isinstance(c,list):out|=calls(c)
    return out
def count(f):return 1+sum(count(c) for c in f[1:] if isinstance(c,list))
def termstock(f,out):
    if f[0] in ("v","0","S","+","*"):
        mp={}
        def canon(t):
            if t[0]=="v":
                if t[1] not in mp:mp[t[1]]=len(mp)
                return ["v",mp[t[1]]]
            return [t[0],*[canon(c) for c in t[1:]]]
        out.add(json.dumps(canon(f),separators=(",",":")))
        for c in f[1:]:
            if isinstance(c,list):termstock(c,out)
    else:
        for c in f[1:]:
            if isinstance(c,list):termstock(c,out)

def main():
    domains={"D0":{"params":["x"],"body":E(x,x)}}
    stages=[]
    for i,(name,ind,others,f,dependencies) in enumerate(targets,1):
        Cname="C"+str(i);prefix="H"+str(i)
        add(Cname,[ind],close(others,f))
        add(prefix+"0",["x"],And(Call(Cname,x),Call("alpha",x),Call("beta",x),Call("gamma",x),Call("delta",x)))
        add(prefix+"1",["x"],close(["y","z"],Im(And(E(A(y,z),x),Call("alpha",z)),Call(prefix+"0",y))))
        add(prefix+"2",["x"],All("y",Im(Call(prefix+"1",y),Call(prefix+"1",A(y,x)))))
        add(prefix+"3",["x"],And(Call(prefix+"2",x),All("y",Im(Call(prefix+"2",y),Call(prefix+"2",M(y,x))))))
        closure=expand(Call(prefix+"3",x))
        prev="D"+str(i-1);curr="D"+str(i)
        domain=And(Call(prev,x),rel(closure,prev))
        assert free(domain)=={"x"}
        assert calls(domain)=={prev}
        domains[curr]={"params":["x"],"body":domain}
        stages.append({"stage":i,"name":name,"induction_variable":ind,"other_parameters":others,
                       "open_target":f,"previous_target_dependencies":dependencies,
                       "unary_C":defs[Cname],"local_closure_macro":prefix+"3",
                       "domain":curr,"domain_nodes_with_previous_domain_opaque":count(domain),
                       "proof_obligations":["inductive_C_in_previous_open_theory",
                           "Nelson_6_1_C_instance","preservation_of_previous_open_axioms",
                           "composition_of_domain_interpretations"]})
    stock=set()
    for d in domains.values():termstock(d["body"],stock)
    path=Path(__file__).with_name("qplus-interpretation-bank.json")
    book=Path(__file__).with_name("nelson-pa-reference.pdf")
    data={"status":"exact acyclic domain formula recipe and source proof binding; ordinary proof rows not emitted",
          "source":{"url":"https://web.math.princeton.edu/~nelson/books/pa.pdf",
                    "sha256":hashlib.sha256(book.read_bytes()).hexdigest(),
                    "printed_pages":[8,9,16,17,18,19,20,21,22],
                    "pdf_zero_based_pages":[17,18,25,26,27,28,29,30,31]},
          "base":"Q0 is Q with uniquely defined predecessor; eliminate predecessor by its fixed graph.",
          "local_macro_definitions":defs,"domains":domains,"stages":stages,
          "domain_for_Qplus":"D9",
          "interpretation":{"dimension":1,"equality":"literal equality",
                            "zero":"0","successor":"S","addition":"+","multiplication":"*",
                            "order":"exists z (D9(z) and x+z=y)",
                            "quantifier_rule":"forall x A becomes forall x (D9(x) -> A^D9), and analogously exists.",
                            "predecessor_graph":"Sy=x or (x=0 and y=0)"},
          "domain_term_templates":[json.loads(t) for t in sorted(stock)],
          "remaining":"Need exact finite IDelta0 proof-instance registry for T_C, local-cut composition, and ordinary proof-row replay."}
    path.write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
    receipt={"status":"PASS scoped free variables, acyclic previous-domain references, nine fixed stages",
             "source_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
             "bank_sha256":hashlib.sha256(path.read_bytes()).hexdigest(),
             "domain_macro_nodes":{k:count(v["body"]) for k,v in domains.items()},
             "domain_term_templates":len(stock),"limit":data["status"]}
    Path(__file__).with_name("qplus-interpretation-checks.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(receipt))
if __name__=="__main__":main()
