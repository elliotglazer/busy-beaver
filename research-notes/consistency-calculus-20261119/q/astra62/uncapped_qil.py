"""Compile an independent uncapped image using immutable common solver forms."""
import hashlib
import json
from skeleton_qil import HERE, image, wire, Program, deserialize, serialize, parse_program, BY_NAME
from skeleton import BadSkeleton, Equations, RULES, Th, F
from random import Random

def revise(tree):
    if not isinstance(tree,list):
        return tree
    if tree == ["measure","n","joined","old","cap"]:
        return ["passes","n","joined","nil",["add","n",1]]
    return [revise(x) for x in tree if x!="cap"]

def compile_forms(blank):
    forms=[revise(x) if x[1]=="build" else x for x in image()
           if x[1] not in {"total","sweep","passes","measure","verify"}]
    forms+=parse_program((HERE/"uncapped.qil").read_text())
    if blank:
        for name in ("horn_generator.qil","horn_blank.qil"):
            forms+=parse_program((HERE/name).read_text())
    return forms

def oracle(rows,target):
    if not rows:
        return "empty"
    eq=Equations()
    roots=[]
    for rid,refs in rows:
        _,head,body=RULES[rid]
        scope={}
        roots.append(eq.pattern(head,scope))
        for term,pre in zip(body,refs):
            eq.pending.append((eq.pattern(term,scope),roots[pre]))
    if target:
        eq.pending.append((roots[-1],eq.pattern(Th(F),{})))
    try:
        eq.solve()
    except BadSkeleton:
        return "clash"
    active=set()
    done=set()
    def visit(node):
        node=eq.find(node)
        if node in active:
            return False
        if node in done:
            return True
        active.add(node)
        for child in (eq.shape[node] or (None,()))[1]:
            if not visit(child):
                return False
        active.remove(node)
        done.add(node)
        return True
    return "accept" if all(visit(i) for i in range(len(eq.parent))) else "cycle"

def main():
    rec={}
    for blank in (False,True):
        forms=compile_forms(blank)
        buf,meta=serialize(forms)
        bits=meta["serialized_bits"]
        name="uncapped-blank" if blank else "uncapped-verifier"
        (HERE/(name+".qilb")).write_bytes(buf)
        rec[name]={"bits":bits,"sha256":hashlib.sha256(buf).hexdigest()}
        rt=Program(deserialize(buf,bits))
    rng=Random(456)
    cases=[[(BY_NAME["nf-F"],())]+[(BY_NAME["nf-I"],(i,i)) for i in range(24)],
           [(BY_NAME["K"],()),(BY_NAME["MP"],(0,0))]]
    for rid,(_,_,prem) in enumerate(RULES):
        cases.append([(BY_NAME["K"],()),(rid,(0,)*len(prem))])
    for _ in range(80):
        rows=[]
        for j in range(6):
            rid=rng.choice([i for i,(_,_,ps) in enumerate(RULES) if j or not ps])
            rows.append((rid,tuple(rng.randrange(j) for _ in RULES[rid][2])))
        cases.append(rows)
    counts={}
    for i,rows in enumerate(cases):
        for mode in (0,1):
            verdict=oracle(rows,mode)
            got,stats=rt.run("verify",[wire(rows),mode],limit=10000000)
            assert got==int(verdict=="accept"),(rows,mode,verdict,got)
            counts[verdict]=counts.get(verdict,0)+1
            if i==0 and not mode:
                assert got
                rec["doubling_depth"]=24
                rec["doubling_steps"]=stats["expression_steps"]
    assert counts["cycle"] and counts["clash"]
    rec.update(oracle=counts,full_B_equivalence=False,literal_states=None)
    (HERE/"uncapped-receipt.json").write_text(json.dumps(rec,indent=2)+"\n")
    print(rec)
if __name__=="__main__":
    main()

