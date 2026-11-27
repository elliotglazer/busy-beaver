"""Compile and bounded-replay the full skeleton verifier on the existing QIL1 VM."""
from horn_qil import HERE,RULES,CODES,word,parse_program,serialize,deserialize,Program
from horn_translate import BY_NAME,compile_rows,q
from skeleton import erase,rebuild,BadSkeleton
import hashlib,json

def compile_rule(con,prem):
    slots=[];known={}
    def intern(t):
        if t in known:return known[t]
        shape=[] if isinstance(t,str) else [CODES[t[0]],*(intern(c) for c in t[1:])]
        i=len(slots);slots.append(shape);known[t]=i
        return i
    roots=[intern(t) for t in (con,*prem)]
    return [roots,*slots]

def wire(s):
    return word([[r,*(j-i-1 for i in refs)] for j,(r,refs) in enumerate(s)])

def image(blank=False):
    base=parse_program((HERE/"horn_total.qil").read_text())
    helpers=[x for x in base if x[1] in ("odd","cell","unpack","at")]
    solver=parse_program((HERE/"skeleton.qil").read_text())
    tables=[compile_rule(con,prem) for _,con,prem in RULES]
    forms=helpers+solver+[["data","rules",tables],["data","init",[[0,CODES["F"]],[1,CODES["Th"],0]]]]
    if blank:
        forms+=parse_program((HERE/"horn_generator.qil").read_text())
        code=(HERE/"horn_blank.qil").read_text().replace("(verify out 1)","(verify out 1 m)")
        forms+=parse_program(code)
    return forms

def main():
    stats={}
    for blank in (False,True):
        stem="skeleton-blank" if blank else "skeleton-verifier"
        forms=image(blank)
        buf,ms=serialize(forms);(HERE/(stem+".qilb")).write_bytes(buf)
        rt=Program(deserialize(buf,ms["serialized_bits"]))
        stats[stem]={"bits":ms["serialized_bits"],"bytes":len(buf),"sha256":hashlib.sha256(buf).hexdigest(),"functions":sum(x[0]=="def" for x in forms)}
    samples=[erase(compile_rows([(7,q.EQ_AXIOMS[i],[i])])) for i in range(6)]
    samples += [[(BY_NAME["K"],())],[(BY_NAME["K"],()),(BY_NAME["MP"],(0,0))],
                [(BY_NAME["nf-F"],()),(BY_NAME["nf-I"],(0,0))],
                [(BY_NAME["K"],()),(BY_NAME["GEN"],(0,))]]
    maxsteps=0;cases=0
    for s in samples:
        p=wire(s)
        for cap in (1,8,80):
            for mode in (0,1):
                from horn import Th,F
                try:rebuild(s,cap,Th(F) if mode else None);want=1
                except BadSkeleton:want=0
                actual,data=rt.run("verify",[p,mode,cap],limit=3000000)
                assert actual==want,(s,cap,mode,actual,want)
                maxsteps=max(maxsteps,data["expression_steps"]);cases+=1
    for p in [*range(64),word([[999]]),word([[BY_NAME["MP"],0,0]]),word([[0,0]])]:
        actual,data=rt.run("verify",[p,1,20],limit=500000)
        assert actual==0
    stats.update({"oracle_cases":cases,"malformed_or_nonproof_inputs":67,"max_steps":maxsteps,"unbounded_blank_executed":False,"TM_state_count":None})
    print(json.dumps(stats))
    (HERE/"skeleton-qil-receipt.json").write_text(json.dumps(stats,indent=2)+"\n")
if __name__=="__main__":main()
