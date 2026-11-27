"""Independent, bounded PRA243 AX review. Only writes the owned EFA report."""
from pathlib import Path
import json, hashlib, re, time
from collections import Counter
ROOT=Path(__file__).resolve().parents[2]
OWN=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def graph(rows):
    trie={}; spans={}; leaves=[]
    for i,(p,op,arg) in enumerate(rows):
        t=trie
        for b in p:
            assert "leaf" not in t
            t=t.setdefault(b,{})
        assert not t
        t["leaf"]=i
    def walk(t,p):
        if "leaf" in t:
            assert len(t)==1
            lo=t["leaf"]; leaves.append(lo); ans=(lo,lo+1)
        else:
            assert set(t)=={"0","1"}
            l=walk(t["0"],p+"0"); r=walk(t["1"],p+"1")
            assert l[1]==r[0];ans=(l[0],r[1])
        spans[p]=ans
        return ans
    assert walk(trie,"")==(0,len(rows)) and leaves==list(range(len(rows)))
    def jump(p,bit,k):
        assert k>0
        for j in range(len(p)-1,-1,-1):
            if p[j]==bit:
                k-=1
                if not k:
                    a,b=spans[p[:j]]
                    return (b if b<len(rows) else None) if bit=="0" else a
        raise AssertionError("malformed cut")
    out=[]
    for i,(p,op,arg) in enumerate(rows):
        nxt=i+1 if i+1<len(rows) else None
        ds=[nxt] if op=="CI" else [jump(p,"0",1),nxt] if op=="CD" else [jump(p,"0",arg)] if op=="CB" else [jump(p,"1",arg)] if op=="CC" else []
        assert op in ("CI","CD","CB","CC","CH") and all(x is not None for x in ds)
        out.append(ds)
    return out
def signature(rows,g,lo,hi):
    ans=[]
    for i in range(lo,hi):
        _,op,arg=rows[i]
        code=(op,arg) if op in ("CI","CD") else ("halt",None) if op=="CH" else ("jump",None)
        ds=tuple(x-lo for x in g[i]); assert all(0<=x<=hi-lo for x in ds)
        ans.append((*code,ds))
    return tuple(ans)
def add(a,b):
    if a==0:return b
    if b==0:return a
    if isinstance(a,int) and isinstance(b,int):return a+b
    if isinstance(b,int) and isinstance(a,tuple) and a[0]=="plus" and isinstance(a[2],int):return ("plus",a[1],a[2]+b)
    return ("plus",a,b)
def pair4(a,b):
    if isinstance(a,int) and isinstance(b,int):return 4*((a+b)*(a+b+1)//2+b)
    return ("pair4",a,b)
FUN={"compose":pair4,"imp":pair4,"pairing":lambda a,b:add(pair4(a,b),3),"equal":lambda a,b:add(pair4(a,b),2),"iterate":lambda a,b:add(pair4(a,b),2)}
def parse(s,env):
    toks=re.findall(r"[A-Za-z][A-Za-z0-9]*|[()]",s); j=0
    def expression():
        nonlocal j
        t=toks[j];j+=1
        if t=="(":
            v=expression();assert toks[j]==")";j+=1;return v
        if t in FUN:
            a=expression();b=expression();return FUN[t](a,b)
        assert t in env,t
        return env[t]
    v=expression();assert j==len(toks),(s,toks[j:]);return v

def main():
    start=time.monotonic()
    proof=ROOT/"lanes/pra-lean/pra243-ax-producer-source.txt"
    checker=ROOT/"lanes/pra-lean/check-pra243-ax-producer.py"
    evidence=ROOT/"lanes/pra-lean/pra243-ax-producer-check.json"
    for p,h in [(proof,"34be1d00f0598dc81cda33cca2052e724450147727536acb3f8d12f9b6172395"),(checker,"6085b8b8cbe546407dcfdc456ccea08f5f7cd634fd70642605f696e5ed483470"),(evidence,"a42451f1998ddc0b0354c7c5b36479d39ec9c45a9c0f9b3394d6753530df7271")]:assert sha(p)==h
    ev=json.loads(evidence.read_text(encoding="utf-8"))
    for pin in ev["pins"]:assert sha(ROOT/pin["path"])==pin["sha256"],pin
    cr=json.loads((ROOT/ev["pins"][0]["path"]).read_text());br=json.loads((ROOT/ev["pins"][1]["path"]).read_text())
    cg,bg=graph(cr),graph(br)
    templates={"push":(50,69),"copyH":(69,76),"copyD":(95,102),"copyA":(389,396),"cons":(102,129),"incT":(129,130),"readH":(131,145),"readD":(224,238)}
    refs={k:signature(br,bg,*v) for k,v in templates.items()}
    blocks=[];at=50
    while at<3800:
        found=[]
        for name,(lo,hi) in templates.items():
            end=at+hi-lo
            if end>3800:continue
            try:sig=signature(cr,cg,at,end)
            except AssertionError:continue
            if sig==refs[name]:found.append((name,at,end))
        assert len(found)==1,(at,found)
        blocks.append(found[0]);at=found[0][2]
    assert blocks==[tuple(x) for x in ev["macro_blocks"]]
    counts=dict(Counter(x[0] for x in blocks))
    assert counts==dict(push=77,copyH=20,copyD=23,copyA=10,cons=64,incT=160,readH=1,readD=1)
    assert len(blocks)==356 and sum(hi-lo for _,lo,hi in blocks)==3750
    text=(ROOT/"lanes/champion-lean-build/project/Champion/PRA243/Meaning.lean").read_text(encoding="utf-8")
    horn=text.split("namespace Horn",1)[1].split("end Horn",1)[0]
    for decl in ["def compose (a b : Nat) : Nat := 4 * pair a b","def pairing (a b : Nat) : Nat := 4 * pair a b + 3","def iterate (a b : Nat) : Nat := 4 * pair a b + 2","def equal (a b : Nat) : Nat := 4 * pair a b + 2","def imp (a b : Nat) : Nat := 4 * pair a b"]:assert decl in horn
    constants={"zero":0,"succ":5,"left":1,"right":9}
    for name,value in constants.items():assert f"def {name} : Nat := {value}" in horn
    for name in ["identity","base","advance"]:
        rhs=re.search(r"def "+name+r" : Nat := ([^\n]+)",horn)[1]
        constants[name]=parse(rhs,constants)
    env=dict(constants,a=add("d","x"),b=add("h","y"),c="c")
    decls=horn.split("inductive Derivation : Nat",1)[1].split("where",1)[1]
    schemas=[];names=[]
    for block in re.split(r"\n  \| ",decls)[1:]:
        name=block.split()[0]
        if name=="mp":continue
        rhs=block.split(": Derivation",1)[1].strip()
        schemas.append(parse(rhs,env));names.append(name)
    assert len(schemas)==11 and names==["assoc","zero","left","right","iterBase","iterStep","commonOrigin","composeFirst","composeSecond","pairExt","iterUnique"]
    t="T";d="d";h="h";a="c";stack=[];fields=["y","x"];snap={}
    for op,lo,hi in blocks:
        if op=="push":stack.insert(0,t);t=0
        elif op=="cons":assert stack;t=pair4(stack.pop(0),t)
        elif op=="incT":t=add(t,1)
        elif op=="copyA":t=add(t,a)
        elif op=="copyD":t=add(t,d)
        elif op=="copyH":t=add(t,h)
        elif op=="readD":d=add(d,fields.pop(0))
        elif op=="readH":h=add(h,fields.pop(0))
        else:raise AssertionError(op)
        if hi in (69,71,85,99,3800):snap[hi]=[t,list(stack),d,h,list(fields)]
    assert stack==schemas[::-1]+[2,"T"] and len(stack)==13
    assert t==pair4(FUN["equal"](0,5),1)==13948
    assert a=="c" and d==env["a"] and h==env["b"] and fields==[]
    assert snap[69][:2]==[0,["T"]] and snap[71][:2]==[2,["T"]]
    assert snap[85][2:]==["d",env["b"],["x"]] and snap[99][2:]==[env["a"],env["b"],[]]
    for i in range(3658,3693):
        assert cr[i+142][1:]==br[i][1:]
        assert cg[i+142]==[j+142 for j in bg[i]]
    assert cg[3834]==[3941] and cg[3941]==[25] and cr[3941][1] in ("CB","CC")
    # Independent finite regression of guard instructions, not a proof of all-input termination.
    cases=0
    for c in range(5):
      for aa in range(5):
       for bb in range(5):
        for top in (0,1,13948):
            r=[7,top,23,c,aa,bb,0,0,19];pc=3800;steps=0
            while pc!=25:
                _,op,arg=cr[pc];dst=cg[pc]
                if op=="CI":r[arg]+=1;pc=dst[0]
                elif op=="CD":
                    if r[arg]==0:pc=dst[0]
                    else:r[arg]-=1;pc=dst[1]
                elif op in ("CB","CC"):pc=dst[0]
                else:raise AssertionError(op)
                steps+=1;assert steps<30000
            assert r==[7,0 if c==aa or c==bb else top,23,0,0,0,0,0,19]
            cases+=1
    startup=ROOT/"lanes/pra-lean/pra243-startup-checkpoints.json"
    assert sha(startup)=="7572d74d816b975295a14ed073c64d80d1129936651d4daeca1d5a750b1c0532"
    sf=json.loads(startup.read_text(encoding="utf-8"))["final_frame"]
    assert sf["source_site"]==50 and sf["gap"]==13 and len(sf["physical_file"])==66
    assert [sf["physical_file"][i] for i in [6,2,0,4,3,7,8,5,1]]==[4,0,0,0,0,0,0,0,0]
    # Negative controls test actual independent comparisons.
    altered=[x[:] for x in cg];altered[50]=[cg[50][0]+1,cg[50][1]]
    assert signature(cr,altered,50,69)!=refs["push"]
    assert stack!=schemas+[2,"T"] and stack!=schemas[::-1]+["T"] and stack!=schemas[::-1]+[2,2,"T"]
    assert t!=268 and t!=7324
    elapsed=time.monotonic()-start;assert elapsed<25
    result={"status":"PASS_SOURCE_REVIEW_NOT_LEAN","proof":{"path":str(proof.relative_to(ROOT)),"sha256":sha(proof)},"checker":{"path":str(checker.relative_to(ROOT)),"sha256":sha(checker)},"producer_evidence":{"path":str(evidence.relative_to(ROOT)),"sha256":sha(evidence)},"pins_checked":len(ev["pins"]),"primitive_macro_rows":3750,"macro_count":356,"macro_counts":counts,"schema_names_parsed_from_frozen_meaning":names,"schema_count":11,"saved_stack_entries_including_dummy_and_old_top":13,"dummy_count":1,"bridge":13948,"guard_rows":35,"guard_relocation":142,"return_path":[50,3800,3941,25],"finite_guard_regressions_not_unbounded_proof":cases,"negative_controls":["branch changed","head order reversed","dummy missing","dummy duplicated","old bridge268","EFA bridge7324"],"seconds":elapsed,"required_corrections":[],"scope":"Exact arbitrary-input AX producer and startup completion only. Generic natural-induction proof bodies were read separately; finite regressions are not an all-input proof.","consumed_pins":ev["pins"]}
    raw=(json.dumps(result,indent=2)+"\n").encode("utf-8");assert len(raw)<3*1024**2
    out=OWN/"pra-ax-producer-independent-check.json";out.write_bytes(raw)
    print(json.dumps({k:result[k] for k in ["status","pins_checked","primitive_macro_rows","macro_count","bridge","seconds"]}))
    print(sha(out),len(raw))
if __name__=="__main__":main()
