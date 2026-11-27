"""Exact maximum arithmetic-term depth of the pinned interpretation formula DAGs.
No proof-row bank depth is claimed.
"""
import hashlib,json
from pathlib import Path
ROOT=Path(__file__).parent
def merge(*maps):
    out={}
    for m in maps:
        for k,v in m.items():out[k]=max(out.get(k,-1),v)
    return out
def shift(m,n):return {k:v+n for k,v in m.items()}
summaries={}
def term(f,env):
    op=f[0]
    if op=="v":return env.get(f[1],{f[1]:0})
    if op in ("0","c"):return {"#":0}
    assert op in ("S","+","*"),op
    return shift(merge(*(term(c,env) for c in f[1:])),1)
def formula(f,env):
    op=f[0]
    if op=="call":
        params,s=summaries[f[1]]
        args=dict(zip(params,f[2:]))
        parts=[]
        for k,depth in s.items():
            if k=="#":parts.append({"#":depth})
            else:parts.append(shift(term(args[k],env),depth))
        return merge(*parts)
    if op in ("all","exists"):
        ne=dict(env);ne[f[1]]={"#":0}
        return formula(f[2],ne)
    if op=="=":return merge(term(f[1],env),term(f[2],env))
    assert op in ("and","or","not","imp"),op
    return merge(*(formula(c,env) for c in f[1:]))
def main():
    q=json.loads((ROOT/"qplus-interpretation-bank.json").read_text())
    c=json.loads((ROOT/"cantor-induction-interpretation.json").read_text())
    t=json.loads((ROOT/"cantor-finite-theory.json").read_text())
    results={}
    for name,rec in [*q["domains"].items(),*c["Q_language_relativized_definitions"].items()]:
        env={p:{p:0} for p in rec["params"]}
        su=formula(rec["body"],env)
        assert set(su)<=(set(rec["params"])|{"#"}),(name,su)
        summaries[name]=(rec["params"],su)
        results[name]={"offsets":su,"depth_at_variable_arguments":max(su.values(),default=0)}
    final=formula(c["domain_for_T_C"]["body"],{"x":{"x":0}})
    originals={n:max(formula(v["ordinary_Q_language"],{}).values(),default=0) for n,v in t["axioms"].items()}
    d=max(max(v["depth_at_variable_arguments"] for v in results.values()),max(final.values()),max(originals.values()))
    out={"status":"PASS exact formula-DAG term-depth accounting",
         "source_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
         "definitions":results,"final_domain_offsets":final,"ordinary_T_C_axiom_depths":originals,
         "maximum_fixed_graph_term_depth":d,
         "unary_term_stock":{"construction":"All ordinary Q terms of depth at most d over0 and the firstN variable labels.",
                            "d":d,"size_recurrence":"C_0=N+1; C_(i+1)=N+1+C_i+2*C_i^2",
                            "polynomial_degree_upper_bound":2**d},
         "limit":"Covers the complete expanded fixed theory/domain/graph formulas. Fixed arithmetic/interpretation proof-row templates and arbitrary translated proof terms require their separate bank bound."}
    (ROOT/"cantor-term-stock-checks.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
    print(json.dumps({k:v for k,v in out.items() if k!="definitions"}))
if __name__=="__main__":main()
