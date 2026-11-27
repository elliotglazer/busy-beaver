"""Explicit candidate finite induction registry and composed interpretation domain.
All matrices are bounded and fixed. Completeness of the registry is a paper proof obligation.
No ordinary proof-row replay is claimed.
"""
import hashlib,json
from pathlib import Path
import cantor_finite_theory as t
g=t.g
V,C,A,M,E,Le,Lt,And,Or,Not,Im,Ex,All,Call,H=(getattr(g,n) for n in
 ("V","C","A","M","E","Le","Lt","And","Or","Not","Im","Ex","All","Call","H"))
Fa,Fe=t.Fa,t.Fe
s,x,y,z,a,b,c,d,q,r,n,u,D,Cp,w,m,U,K,j,l=map(V,
 ["s","x","y","z","a","b","c","d","q","r","n","u","D","C","w","m","U","K","j","l"])
registry=[]
def add(name,params,body,proof):
    rec={"name":name,"params":["s",*params],"body":body,"step_recipe":proof}
    registry.append(rec);g.add("Theta_"+name,rec["params"],body)
add("add_cancel",["x","y"],Im(E(A(x,s),A(y,s)),E(x,y)),
    "At0 use right-zero. AtS(s), right-successor and successor injectivity reduce to the prior instance.")
add("order_compare",["y"],Or(Le(s,y),Le(y,s)),
    "Use0+y=y. Given s<=y take y=s+z; z0 or z=S(v) gives y<=S(s) or S(s)<=y. The other branch is transitive.")
add("division_prefix",["D"],All("a",s,All("d",D,Im(Lt(C(0),d),
    Ex("q",a,Ex("r",a,And(E(a,A(M(d,q),r)),Lt(r,d))))))),
    "At new a keep quotient and increment remainder, or reset remainder and increment quotient.")
psum=A(a,b)
add("unpair_prefix",[],All("n",s,Ex("a",n,Ex("b",n,
    E(M(C(2),n),A(M(psum,A(psum,C(1))),M(C(2),b)))))),
    "Pair(0,0,0). If a>0 move to(a-1,b+1); otherwise move to(b+1,0).")
add("power_compare_prefix",[],All("b",s,All("a",b,Im(And(Call("Pow2",a),Call("Pow2",b)),
    Ex("q",b,E(b,M(a,q)))))),
    "Strong prefix: unit is immediate; otherwise halve both powers and use the smaller-b instance.")
add("power_product_prefix",["C"],All("a",s,All("b",Cp,
    Im(And(Call("Pow2",a),Call("Pow2",b)),Call("Pow2",M(a,b))))),
    "Strong prefix: unit is immediate; halve the first power, retain b<=C, then double the product.")
add("next_power_prefix",[],All("v",s,Ex("b",A(M(C(2),V("v")),C(1)),Call("NextPower",V("v"),b))),
    "Keep the previous b until v+1=b; at equality use2b. Base(v,b)=(0,1).")
add("trace_exists_prefix",[],t.aux["TraceExistencePrefix"]["body"],
    "Strong prefix: literal bases0/1/2; use smaller tail trace and polynomially bounded prepend witness.")
add("trace_unique_prefix",["K"],t.aux["LooseTraceUniquenessPrefix"]["body"],
    "Strong prefix in marker sum: unique record/node, divide both nonterminal traces by the shared root factor.")
def matchany(pos):
    return Ex("l",C(1),Call("Match",x,w,m,U,pos,u,l))
add("least_match_prefix",["x","w","m","U","u"],
    Im(Ex("a",s,matchany(a)),Ex("a",s,And(matchany(a),
       All("j",a,Im(Lt(j,a),Not(matchany(j))))))),
    "Retain an earlier least match; if none exists, the new endpoint is the unique first match.")
add("large_key_prefix",["u"],t.aux["LargeKeyLookupPrefix"]["body"],
    "Strong prefix in owner: key<owner and tail<owner, so u>=owner misses the head and retains zero lookup.")

# Every universal quantifier below is explicitly retained in the interpretation graph.
clauses=[]
for i,rec in enumerate(registry):
    ps=["p"+str(i)+"_"+str(j) for j in range(len(rec["params"])-1)]
    cv=V("cut");rv=V("scan")
    def theta_at(v):return Call("Theta_"+rec["name"],v,*map(V,ps))
    formula=Im(And(theta_at(C(0)),All("scan",cv,Im(theta_at(rv),theta_at(A(rv,C(1)))))),theta_at(cv))
    name="IndClause_"+rec["name"]
    g.add(name,["cut",*ps],formula)
    term=Call(name,V("x"),*map(V,ps))
    for p in reversed(ps):term=Fa(p,term)
    clauses.append(term)
g.add("IndGood",["x"],And(*clauses))
g.add("IndDown",["x"],All("y",x,Call("IndGood",y)))
g.add("IndAdd",["x"],Fa("y",Im(Call("IndDown",y),Call("IndDown",A(y,x)))))
g.add("IndCut",["x"],Fa("y",Im(Call("IndAdd",y),Call("IndAdd",M(y,x)))))

newserial=0
def rel(f):
    global newserial
    op=f[0]
    if op=="call":return [op,f[1]+"_D9",*[t.ordinary_term(a) for a in f[2:]]]
    if op=="=":return E(t.ordinary_term(f[1]),t.ordinary_term(f[2]))
    if op=="<=":
        newserial+=1;name="order_witness_"+str(newserial)
        return Fe(name,And(Call("D9",V(name)),E(A(t.ordinary_term(f[1]),V(name)),t.ordinary_term(f[2]))))
    if op in ("all","exists"):
        body=rel(f[2])
        return (Fa if op=="all" else Fe)(f[1],(Im if op=="all" else And)(Call("D9",V(f[1])),body))
    if op in ("all_le","ex_le"):
        guard=rel(Le(V(f[1]),f[2]))
        body=rel(f[3])
        return (Fa if op=="all_le" else Fe)(f[1],
            Im(Call("D9",V(f[1])),Im(guard,body)) if op=="all_le"
            else And(Call("D9",V(f[1])),guard,body))
    assert op in ("and","or","not","imp"),op
    return [op,*[rel(c) for c in f[1:]]]
def calls(f):
    out=set()
    if f[0]=="call":out.add(f[1])
    for c in f[1:]:
        if isinstance(c,list):out|=calls(c)
    return out
def check_target(f):
    op=f[0]
    if op=="call":
        for a in f[2:]:t.check_ordinary(a,True)
        return
    if op in ("all","exists"):check_target(f[2]);return
    if op=="=":
        for a in f[1:]:t.check_ordinary(a,True)
        return
    assert op in ("and","or","not","imp"),op
    for c in f[1:]:check_target(c)

def main():
    matrices={}
    for rec in registry:
        f=t.expand_formula(rec["body"])
        g.check_formula(f)
        assert t.free(f)<=set(rec["params"])
        matrices[rec["name"]]={"params":rec["params"],"body":f,"nodes":t.count(f),"step_recipe":rec["step_recipe"]}
    interpreted={}
    known={"D9"}
    for name,rec in g.defs.items():
        target=rel(rec["body"])
        check_target(target)
        assert t.free(target)<=set(rec["params"]),(name,t.free(target),rec["params"])
        assert calls(target)<=known,(name,calls(target)-known)
        known.add(name+"_D9")
        interpreted[name+"_D9"]={"params":rec["params"],"body":target}
    final=And(Call("D9",x),Call("IndCut_D9",x))
    data={"status":"explicit candidate finite induction registry and fixed domain graph; exhaustiveness needs source review",
          "registry":matrices,"local_cut_definitions":{k:v for k,v in g.defs.items() if k.startswith(("Theta_","Ind"))},
          "Q_language_relativized_definitions":interpreted,
          "domain_for_T_C":{"params":["x"],"body":final},
          "external_domain":"D9 from qplus-interpretation-bank.json",
          "external_domain_sha256":hashlib.sha256(Path(__file__).with_name("qplus-interpretation-bank.json").read_bytes()).hexdigest(),
          "source_url":"https://webpages.ciencias.ulisboa.pt/~fjferreira/RobinsonQ.pdf",
          "source_locator":"Section3, Lemma1, Proposition1 and Theorem2, printedpp8-10",
          "remaining":["independent completeness audit of the eleven induction matrices",
                       "ordinary proof-row bank for arithmetic/model/interpretation obligations",
                       "supplied-proof translator and separately unary blank-search coverage"]}
    dst=Path(__file__).with_name("cantor-induction-interpretation.json")
    dst.write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
    report={"status":"PASS bounded matrix syntax, target Q signature, free variables and acyclic macro calls",
            "source_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "bank_sha256":hashlib.sha256(dst.read_bytes()).hexdigest(),
            "induction_instances":len(matrices),"target_macro_definitions":len(interpreted),
            "matrix_nodes":{k:v["nodes"] for k,v in matrices.items()},
            "limit":data["status"]}
    Path(__file__).with_name("cantor-induction-interpretation-checks.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(report))
if __name__=="__main__":main()
