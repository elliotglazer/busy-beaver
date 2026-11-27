"""Emit the exact finite arithmetic theory T_C and auxiliary bounded induction matrices.
No proof-row derivation is emitted. Imports the already pinned graph generator without running its main.
"""
import copy, hashlib, json
from pathlib import Path
import cantor_cadj_arithmetic_bank as g
V,C,A,M,E,Le,Lt,And,Or,Not,Im,Ex,All,Call,H = (getattr(g,n) for n in
    ("V","C","A","M","E","Le","Lt","And","Or","Not","Im","Ex","All","Call","H"))
def S(t): return ["S",t]
def Fa(v,f): return ["all",v,f]
def Fe(v,f): return ["exists",v,f]
def Iff(a,b): return And(Im(a,b),Im(b,a))
def close(vs,f):
    for v in reversed(vs):f=Fa(v,f)
    return f

# Fixed-cap auxiliary, used ONLY in the bounded proof of trace uniqueness.
K,j,w,m,U,a,v,d,c,k,b,t,d2 = map(V,["K","j","w","m","U","a","v","d","c","k","b","t","d2"])
nxt=M(a,d)
nodecase=Ex("c",C(1),Ex("k",v,Ex("b",C(1),Ex("t",v,Ex("d2",K,
    And(Call("Node",v,c,k,b,t),Call("Record",w,nxt,t,d2)))))))
local=Ex("v",K,Ex("d",K,And(Call("Record",w,a,v,d),Le(nxt,U),Call("Digit",m,a,d,C(1)),
    Or(And(Lt(v,C(2)),E(nxt,U)),
       And(Le(C(2),v),Lt(nxt,U),Call("Bit1",m,nxt),nodecase)))))
g.add("LooseTrace",["K","j","w","m","U"],And(
    Le(j,K),Le(w,K),Le(m,K),Le(U,K),Call("Pow2",U),Le(U,w),Lt(w,M(C(2),U)),
    Lt(m,U),Call("Bit1",m,C(1)),Ex("d",K,Call("Record",w,C(1),j,d)),
    All("a",U,Im(And(Call("Pow2",a),Lt(a,U),Call("Bit1",m,a)),local))))

x,y,z,u=map(V,["x","y","z","u"])
q=[
 ("Q1",["x"],Not(E(S(x),C(0)))),
 ("Q2",["x","y"],Im(E(S(x),S(y)),E(x,y))),
 ("Q3",["x"],E(A(x,C(0)),x)),
 ("Q4",["x","y"],E(A(x,S(y)),S(A(x,y)))),
 ("Q5",["x"],E(M(x,C(0)),C(0))),
 ("Q6",["x","y"],E(M(x,S(y)),A(M(x,y),x))),
 ("Q7",["x"],Im(Not(E(x,C(0))),Fe("y",E(S(y),x))))
]
axioms={name:close(vs,body) for name,vs,body in q}
axioms["CADJ_diagonal"]=Fa("x",Not(Call("Rho",x,x)))
axioms["CADJ_complement_adjoin"]=close(["x","y"],Fe("z",Fa("u",
    Iff(Call("Rho",z,u),Or(Not(Call("Rho",x,u)),E(u,y))))))

def expand_formula(f,env=None):
    env={} if env is None else env
    if not isinstance(f,list):return f
    op=f[0]
    if op=="v":return env.get(f[1],f)
    if op=="c":return f
    if op=="call":
        d=g.defs[f[1]]
        args=[expand_formula(t,env) for t in f[2:]]
        return expand_formula(d["body"],dict(zip(d["params"],args)))
    if op in ("all","exists","all_le","ex_le"):
        g.counter+=1
        bname="b"+str(g.counter)
        nenv=dict(env);nenv[f[1]]=V(bname)
        if op in ("all","exists"):return [op,bname,expand_formula(f[2],nenv)]
        return [op,bname,expand_formula(f[2],env),expand_formula(f[3],nenv)]
    return [op,*[expand_formula(c,env) for c in f[1:]]]

fresh=0
def ordinary(f):
    global fresh
    op=f[0]
    if op=="<=":
        fresh+=1;s="ord"+str(fresh)
        return Fe(s,E(A(ordinary_term(f[1]),V(s)),ordinary_term(f[2])))
    if op in ("all_le","ex_le"):
        guard=ordinary(Le(V(f[1]),f[2]))
        body=ordinary(f[3])
        return (Fa if op=="all_le" else Fe)(f[1],(Im if op=="all_le" else And)(guard,body))
    if op in ("all","exists"):return [op,f[1],ordinary(f[2])]
    if op=="=":return E(ordinary_term(f[1]),ordinary_term(f[2]))
    return [op,*[ordinary(c) for c in f[1:]]]
def ordinary_term(t):
    if t[0]=="c":
        r=C(0)
        for _ in range(t[1]):r=S(r)
        return r
    if t[0]=="v":return t
    return [t[0],*[ordinary_term(c) for c in t[1:]]]

def free(f,bound=frozenset()):
    if f[0]=="v":return set() if f[1] in bound else {f[1]}
    if f[0]=="c":return set()
    if f[0] in ("all","exists"):return free(f[2],bound|{f[1]})
    if f[0] in ("all_le","ex_le"):return free(f[2],bound)|free(f[3],bound|{f[1]})
    return set().union(*(free(c,bound) for c in f[1:] if isinstance(c,list)))
def check_ordinary(f,term=False):
    op=f[0]
    if term:
        if op=="v":return
        if op=="c":assert f[1]==0;return
        assert op in ("S","+","*")
        for c in f[1:]:check_ordinary(c,True)
    elif op in ("all","exists"):check_ordinary(f[2])
    elif op=="=":
        for c in f[1:]:check_ordinary(c,True)
    else:
        assert op in ("and","or","not","imp"),op
        for c in f[1:]:check_ordinary(c)

s=V("s")
trace_exists=All("j",s,Ex("w",H(j),Ex("m",H(j),Ex("U",H(j),Call("Trace",j,w,m,U)))))
vals={v:V(v) for v in ["u1","u2","x","w1","w2","m1","m2"]}
f=Im(And(Le(A(vals["u1"],vals["u2"]),s),
         Call("LooseTrace",K,vals["x"],vals["w1"],vals["m1"],vals["u1"]),
         Call("LooseTrace",K,vals["x"],vals["w2"],vals["m2"],vals["u2"])),
    And(E(vals["w1"],vals["w2"]),E(vals["m1"],vals["m2"]),E(vals["u1"],vals["u2"])))
for name in reversed(list(vals)):f=All(name,K,f)
large_key=All("j",s,Im(Le(j,u),Call("Lookup",j,u,C(0))))
aux={
 "LooseTrace":g.defs["LooseTrace"],
 "TraceExistencePrefix":{"params":["s"],"body":trace_exists},
 "LooseTraceUniquenessPrefix":{"params":["s","K"],"body":f},
 "LargeKeyLookupPrefix":{"params":["s","u"],"body":large_key}
}
def count(x):return 1+sum(count(c) for c in x[1:] if isinstance(c,list))
def main():
    out={}
    for name,f in axioms.items():
        expanded=expand_formula(f)
        literal=ordinary(expanded)
        check_ordinary(literal)
        assert not free(literal),(name,free(literal))
        out[name]={"source_formula":f,"ordinary_Q_language":literal,"nodes":count(literal)}
    expanded_aux={}
    for name,d in aux.items():
        f=expand_formula(d["body"])
        g.check_formula(f)
        assert free(f)<=set(d["params"])
        expanded_aux[name]={"params":d["params"],"body":f,"nodes":count(f)}
    data={"status":"exact finite axiom and bounded auxiliary formulas; proofs not serialized",
          "theory_name":"T_C","axioms":out,"bounded_proof_auxiliaries":expanded_aux,
          "scope":"Nine axioms: ordinary Q plus two explicit arithmetic CADJ sentences. Auxiliary matrices are not extra T_C axioms.",
          "graph_bank_sha256":hashlib.sha256(Path(__file__).with_name("cantor-cadj-arithmetic-bank.json").read_bytes()).hexdigest()}
    dst=Path(__file__).with_name("cantor-finite-theory.json")
    dst.write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
    receipt={"status":"PASS literal signature, closure, bounded auxiliary syntax",
             "source_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
             "theory_sha256":hashlib.sha256(dst.read_bytes()).hexdigest(),
             "axiom_nodes":{k:v["nodes"] for k,v in out.items()},
             "aux_nodes":{k:v["nodes"] for k,v in expanded_aux.items()},
             "limit":"No arithmetic proof checker or emitted Q interpretation proof."}
    Path(__file__).with_name("cantor-finite-theory-checks.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(receipt))
if __name__=="__main__":main()
