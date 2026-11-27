"""Independent bounded STATIC checks. Never imports/evaluates producer source or Lean."""
from pathlib import Path
import hashlib, json, re, time, sys

OWN = Path(__file__).resolve().parent
ROOT = OWN.parents[2]
BASE = "lanes/pra-lean/source-completion-20261119/positive-instance/equational-induction/"
PREFIX = "Champion.PRA243.Proof.EquationCompiler."
SUFFIX = "Champion/PRA243/Proof/EquationCompiler/"
NAMES = ("Goodstein", "TermGoodstein", "FiniteEquations", "CounterConsumer")
NEW = {PREFIX+n: BASE+SUFFIX+n+".lean" for n in NAMES}
RECORD = "review/efa303-renderer-choice-source-accepted-20261119.json"
FORBIDDEN = re.compile(r"\b(?:sorry|sorryAx|admit|unsafe|partial|native_decide|implemented_by)\b|Classical\.(?:choice|epsilon)|(?m:^\s*(?:public\s+)?axiom\b)")
def sha(b): return hashlib.sha256(b).hexdigest()
def read(p): return (ROOT/p).read_text(encoding="utf-8-sig")
def tidy(s): return " ".join(s.split())
def clean(s):
    out=[]; i=0; depth=0; quoted=False
    while i<len(s):
        if depth:
            if s[i:i+2]=="/-": depth+=1; out.extend("  "); i+=2
            elif s[i:i+2]=="-/": depth-=1; out.extend("  "); i+=2
            else: out.append("\n" if s[i]=="\n" else " "); i+=1
        elif quoted:
            if s[i]=="\\" and i+1<len(s): out.extend("  "); i+=2
            elif s[i]=='"': quoted=False; out.append(" "); i+=1
            else: out.append("\n" if s[i]=="\n" else " "); i+=1
        elif s[i:i+2]=="/-": depth=1; out.extend("  "); i+=2
        elif s[i:i+2]=="--":
            j=s.find("\n",i); j=len(s) if j<0 else j
            out.extend(" "*(j-i)); i=j
        elif s[i]=='"': quoted=True; out.append(" "); i+=1
        else: out.append(s[i]); i+=1
    assert depth==0 and not quoted, "unclosed comment/string"
    return "".join(out)
def imports(s): return re.findall(r"(?m)^\s*(?:public\s+)?import\s+([\w.]+)", clean(s))
def decls(s):
    s=clean(s); ms=list(re.finditer(r"(?m)^(def|theorem|inductive)\s+([A-Za-z0-9_]+)\b",s))
    return {m.group(2): {"kind":m.group(1),"line":s.count("\n",0,m.start())+1,
                        "text":s[m.start():ms[i+1].start() if i+1<len(ms) else len(s)].strip()}
            for i,m in enumerate(ms)}
def header(d):
    s=d["text"]; stack=[]; i=0
    while i<len(s):
        c=s[i]
        if not stack and (s[i:i+2]==":=" or re.match(r"\bwhere\b",s[i:])):
            return s[:i].strip()
        if c in "({[": stack.append(c)
        elif c in ")}]": assert stack; stack.pop()
        i+=1
    # Equation-style definitions have leading cases rather than :=
    m=re.search(r"(?m)^\s*\|",s)
    return s[:m.start()].strip() if m else s
def split_top(s, token):
    stack=[]; out=[]; start=0; i=0
    while i<len(s):
        c=s[i]
        if not stack and s.startswith(token,i):
            out.append(s[start:i]); i+=len(token); start=i; continue
        if c in "({[": stack.append(c)
        elif c in ")}]": assert stack; stack.pop()
        i+=1
    out.append(s[start:])
    return out
def named_groups(s):
    groups=[]; i=0
    while i<len(s):
        if s[i].isspace(): i+=1; continue
        if s[i]==":": return groups,s[i+1:].strip()
        if s[i] not in "({[": raise AssertionError("unexpected header "+s[i:i+90])
        a=i; stack=[s[i]]; i+=1
        while stack:
            if s[i] in "({[": stack.append(s[i])
            elif s[i] in ")}]": stack.pop()
            i+=1
        inside=s[a+1:i-1]
        parts=split_top(inside,":")
        assert len(parts)==2,(inside,parts)
        groups.extend((name,tidy(parts[1]),s[a]=="{") for name in parts[0].split())
    return groups,""
def binder_inventory(sources):
    rows=[]; declarations=[]; constructor_names=[]
    def put(module, declaration, line, name, typ, implicit, scope):
        if typ=="Nat" and (implicit or name in {"n","m","k","l","a"}): cls="TYPING"
        elif "Derivation" in typ or "Nonempty" in typ or "DefiningEquation" in typ: cls="SOURCE_PROOF"
        else: cls="SOURCE_DATA"
        rows.append(dict(module=module,declaration=declaration,line=line,binder=name,type=typ,
                         implicit=implicit,scope=scope,classification=cls))
    for module,source in sources.items():
        for name,d in decls(source).items():
            h=header(d)
            declarations.append(dict(module=module,name=name,kind=d["kind"],line=d["line"],header=tidy(h)))
            prefix=re.match(r"(?:def|theorem|inductive)\s+\w+",h).end()
            gs,ret=named_groups(h[prefix:])
            for a,t,im in gs: put(module,name,d["line"],a,t,im,"header")
            parts=split_top(ret,"→")
            for j,part in enumerate(parts[:-1]):
                part=part.strip()
                # Leading dependent Pi and anonymous arrows, including function-valued definitions.
                if part[:1] in "({" and ":" in part and not part.startswith("(∀"):
                    inner=part[1:-1]; nt=split_top(inner,":")
                    if len(nt)==2:
                        for a in nt[0].split(): put(module,name,d["line"],a,tidy(nt[1]),part[0]=="{","leading Pi")
                        continue
                typ=part[1:-1] if part.startswith("(∀") and part.endswith(")") else part
                a="h" if name=="finiteProofFamily" else ("s" if name=="EquationDerivation" and j==1 else "t" if name=="EquationDerivation" and j==2 else "argument")
                put(module,name,d["line"],a,tidy(typ),False,"anonymous leading Pi / datatype index")
            if d["kind"]=="inductive":
                body=d["text"].split("where",1)[1]
                cms=list(re.finditer(r"(?m)^  \|\s+(\w+)",body))
                for ci,cm in enumerate(cms):
                    cn=cm.group(1); constructor_names.append(cn)
                    chunk=body[cm.end():cms[ci+1].start() if ci+1<len(cms) else len(body)]
                    gs,_=named_groups(chunk)
                    line=d["line"]+d["text"][:d["text"].index("where")+5+cm.start()].count("\n")
                    for a,t,im in gs: put(module,name+"."+cn,line,a,t,im,"constructor input")
    nested=[]
    for r in rows:
        # Explicit universal child families. Function-valued data types remain intact in primary rows.
        if r["type"].startswith("∀ i,"):
            q=dict(r);q.update(binder=r["binder"]+".i",type="Fin a" if r["declaration"].endswith(".congr") else "Fin n",
                              classification="SOURCE_DATA",scope="nested universal family index")
            nested.append(q)
    rows.extend(nested)
    return declarations,rows,constructor_names
def exact_source_checks(src):
    c={n:clean(src[PREFIX+n]) for n in NAMES}; d={n:decls(src[PREFIX+n]) for n in NAMES}
    assert sum(len(x) for x in d.values())==43,"declaration set"
    assert not FORBIDDEN.search("\n".join(c.values())),"forbidden executable token"
    rg=tidy(d["Goodstein"]["rawGoodstein"]["text"])
    assert rg.count("Derivation.iterUnique")==2,"two exact uniqueness uses"
    wants=[
      "(pairCongruence sameBase (eqRefl identity))",
      "(pairCongruence leftStep (eqRefl right))",
      "(pairCongruence (eqSymm rightStep) (eqRefl right))",
      "Derivation.mp fs (Derivation.mp fb (Derivation.iterUnique (goodsteinState f) initial transition))",
      "Derivation.mp gs (Derivation.mp gb (Derivation.iterUnique (goodsteinState g) initial transition))",
      "composeSecondEq (eqTrans fu (eqSymm gu)) (compose left right)"]
    assert all(x in rg for x in wants),"premise consumption or common iterator"
    assert "PRA243.Proof.rightIdentity f" in d["Goodstein"]["goodsteinEraseDummy"]["text"],"dummy erasure"
    rz=tidy(d["Goodstein"]["rawGoodsteinZero"]["text"])
    assert "rawGoodstein (compose f left) (compose g left) (compose w recDrop)" in rz and "composeFirstEq leftStep left" in rz and "composeFirstEq rightStep left" in rz and "eqTrans sameBase" in rz,"zero-parameter three-child adapter"
    assert "goodsteinEraseDummy f" in rz and "goodsteinEraseDummy g" in rz,"two dummy eliminations"
    assert "PRA243.Proof.rightIdentity succ" in d["TermGoodstein"]["goodsteinStepContextZero"]["text"],"unary successor identity"
    assert "finCase (.var fzero) (finCase f (fun i => .var i.succ))" in tidy(d["TermGoodstein"]["goodsteinUpdate"]["text"]),"update tuple order"
    grammar=d["FiniteEquations"]["EquationDerivation"]["text"]
    assert re.findall(r"(?m)^  \|\s+(\w+)",grammar)==["defining","refl","symm","trans","congr","subst","goodstein"],"finite grammar"
    assert ": {n : Nat} → StandardPRA.Term n → StandardPRA.Term n → Type where" in tidy(grammar),"exact intermediate carriers"
    assert "(d : StandardPRA.DefiningEquation s t)" in grammar,"frozen defining Prop"
    assert "(q : EquationDerivation t u)" in grammar,"common transitivity middle"
    assert "(p : ∀ i, EquationDerivation (as i) (bs i))" in grammar,"all congruence children"
    assert "(rightStep : EquationDerivation (w.subst (goodsteinUpdate g)) (g.subst goodsteinStep))" in tidy(grammar),"third child orientation"
    ei=tidy(d["FiniteEquations"]["equationInstance"]["text"])
    assert "Nonempty (Derivation (equal" in tidy(header(d["FiniteEquations"]["equationInstance"])),"Prop aggregate"
    assert "finiteProofFamily _" in ei and "(fun i => ih i sigma)" in ei,"finite child assembly"
    assert "ihBase (k := 0) (fun i : Fin 0 => (Fin.elim0 i : StandardPRA.Term 1))" in ei,"empty base context"
    assert "termGoodsteinZero f g w hb hl hr" in ei and "termGoodstein f g w hb hl hr" in ei,"both induction branches"
    assert "ihLeft (k := 0)" in ei and "ihRight (k := 0)" in ei and "ihLeft (k := n + 1)" in ei and "ihRight (k := n + 1)" in ei,"all step children"
    assert ei.count("substituteEquation f g")==2,"outer substitution after induction"
    assert "closedGoodsteinBase" in ei and "termSubstIdentity" in ei,"exact frozen substitution transports"
    ce=tidy(d["CounterConsumer"]["counterEquation"]["text"])
    assert "counterBaseProof counterStepProof counterComparisonStep" in ce,"real three-premise counter consumer"
    assert ".recZero (.zero 0) counterStep" in c["CounterConsumer"] and ".defining (.zero 0)" in c["CounterConsumer"],"actual counter base leaves"
    assert "closedEquation (counterInstance t)" in c["CounterConsumer"],"closed counter consumer"
    assert "equationInContext counterEquation" in c["CounterConsumer"],"same-context counter consumer"
    assert "not StandardPRA.Derivation" in src[PREFIX+"FiniteEquations"],"intermediate scope disclaimer"
    return True
def negative_controls(src, frozen):
    controls=[]
    mutations=[
      ("base premise unused","Goodstein","pairCongruence sameBase","pairCongruence (eqRefl zero)"),
      ("left step premise unused","Goodstein","pairCongruence leftStep","pairCongruence (eqRefl right)"),
      ("third premise not reversed","Goodstein","(eqSymm rightStep)","rightStep"),
      ("second uniqueness missing","Goodstein","Derivation.iterUnique (goodsteinState g)","Derivation.iterBase (goodsteinState g)"),
      ("dummy identity unpaid","Goodstein","PRA243.Proof.rightIdentity f","eqRefl f"),
      ("zero adapter loses child","Goodstein","composeFirstEq rightStep left","composeFirstEq leftStep left"),
      ("unary successor identity unpaid","TermGoodstein","PRA243.Proof.rightIdentity succ","eqRefl succ"),
      ("index previous swapped","TermGoodstein","finCase (.var fzero) (finCase f (fun i => .var i.succ))","finCase f (finCase (.var fzero) (fun i => .var i.succ))"),
      ("transitivity middle changed","FiniteEquations","(q : EquationDerivation t u)","(q : EquationDerivation s u)"),
      ("congruence children dropped","FiniteEquations","(p : ∀ i, EquationDerivation (as i) (bs i))","(p : EquationDerivation (as fzero) (bs fzero))"),
      ("premise oracle constructor","FiniteEquations","  | refl {n : Nat}","  | premise {n : Nat} {s t : StandardPRA.Term n} : EquationDerivation s t\n  | refl {n : Nat}"),
      ("Prop aggregate removed","FiniteEquations","Nonempty (Derivation (equal (termCode (s.subst sigma))","Derivation (equal (termCode (s.subst sigma))"),
      ("missing right induction child","FiniteEquations","termGoodsteinZero f g w hb hl hr","termGoodsteinZero f g w hb hl hl"),
      ("empty base transport lost","FiniteEquations","ihBase (k := 0) (fun i : Fin 0 => (Fin.elim0 i : StandardPRA.Term 1))","ihBase (k := 0) StandardPRA.Term.var"),
      ("counter consumer loses child","CounterConsumer","counterBaseProof counterStepProof counterComparisonStep","counterBaseProof counterStepProof counterStepProof"),
      ("closed counter consumer disconnected","CounterConsumer","closedEquation (counterInstance t)","equationInContext counterEquation"),
      ("admission injection","Goodstein","namespace PRA243.EquationCompiler","namespace PRA243.EquationCompiler\naxiom injected : False"),
      ("comment hiding control","Goodstein","namespace PRA243.EquationCompiler","namespace PRA243.EquationCompiler\n/- safe /- sorry -/ comment -/\nsorry"),
    ]
    for label,n,old,new in mutations:
        m=dict(src); assert old in m[PREFIX+n],label
        m[PREFIX+n]=m[PREFIX+n].replace(old,new,1)
        try: exact_source_checks(m)
        except AssertionError: controls.append({"name":label,"result":"REJECTED_STATIC_MUTATION"})
        else: raise AssertionError("negative control accepted: "+label)
    # Hash rejection tests do not mutate a real file.
    f=frozen[0]; b=(ROOT/f["path"]).read_bytes()
    assert sha(b+b"\n")!=f["sha256"]; controls.append({"name":"frozen input byte change","result":"REJECTED_HASH_MUTATION"})
    assert not FORBIDDEN.search(clean('/- sorry /- axiom -/ -/\n-- admit\n"unsafe"'))
    controls.append({"name":"comments/strings do not count as executable admissions","result":"ACCEPTED_LEXER_CONTROL"})
    return controls
def collect():
    cpu=time.process_time(); wall=time.perf_counter()
    pinmap=json.loads(read(BASE+"input-pins.json"))
    producer=json.loads(read(BASE+"handoff.json"))
    pinmap.update({BASE+k:v for k,v in producer["files"].items()})
    frozen=json.loads(read(RECORD))["frozen_inputs"]; assert len(frozen)==15
    pinmap.update({f["path"]:f["sha256"] for f in frozen})
    # Pin the review provenance and producer handoff as inputs, not correctness evidence.
    for p in [BASE+"handoff.json",RECORD]:
        pinmap[p]=sha((ROOT/p).read_bytes())
    pins=[]
    for p,want in sorted(pinmap.items()):
        b=(ROOT/p).read_bytes(); actual=sha(b)
        assert actual==want,"input pin mismatch: "+p
        pins.append(dict(path=p,sha256=actual,bytes=len(b)))
    src={m:read(p) for m,p in NEW.items()}
    exact_source_checks(src)
    # Derive module resolution from actual pinned paths; do not reuse producer closure.
    lookup={}
    for p in pinmap:
        if p.endswith(".lean") and "/Champion/" in p:
            mod="Champion."+p.split("/Champion/",1)[1][:-5].replace("/",".")
            if mod in lookup: assert lookup[mod]==p,"ambiguous pinned module"
            lookup[mod]=p
    edges=[]; closure={}; active=set(); frontier=set()
    drafts={f["path"] for f in frozen if f["path"].endswith(".lean") and f["path"].startswith("lanes/") and not f["path"].endswith("Meaning.lean")}
    def visit(m):
        assert m not in active,"source import cycle"
        if m in closure:return
        if m not in lookup: frontier.add(m);return
        p=lookup[m]; assert p not in drafts,"draft target import"
        text=read(p); c=clean(text)
        assert not FORBIDDEN.search(c),"forbidden token in closure "+p
        active.add(m)
        im=imports(text)
        closure[m]=dict(path=p,sha256=sha((ROOT/p).read_bytes()),imports=im)
        for q in im:edges.append([m,q]);visit(q)
        active.remove(m)
    for m in NEW:visit(m)
    assert len(closure)==14 and frontier=={"M6.Zip"},"unexpected closure"
    ds,br,ctors=binder_inventory(src)
    assert len(ds)==43 and ctors==["defining","refl","symm","trans","congr","subst","goodstein"]
    controls=negative_controls(src,frozen)
    draft_status=[]
    for p in sorted(drafts):
        count=len(re.findall(r"\bsorry\b",clean(read(p))))
        assert count==1,"registered draft changed "+p
        draft_status.append({"path":p,"registered_sorry_count":count,"status":"FROZEN_UNPROVED"})
    assert len(draft_status)==8
    counts={x:sum(r["classification"]==x for r in br) for x in ("SOURCE_DATA","SOURCE_PROOF","TYPING")}
    result=dict(status="INDEPENDENT_STATIC_CHECKS_PASS_SOURCE_ONLY",input_pins=pins,
      producer_input_pins_rehashed=52,producer_artifact_pins_rehashed=9,frozen_inputs=frozen,
      source_closure=closure,import_edges=edges,external_import_frontier=["M6.Zip"],
      external_frontier_limit="No M6/kernel/stdlib axiom closure audited or executed; these are pinned Champion-source dependencies only.",
      declarations=ds,binders=br,binder_counts=counts,constructors=ctors,controls=controls,
      draft_status=draft_status,builds=0,replays=0,source_or_machine_execution=0,remote_actions=0,
      SEALED_THIS_TURN=0,prior_or_frozen_edits=0,
      lexical_source_tokens=sum(len(re.findall(r"\S+",clean(s))) for s in src.values()),
      source_bytes=sum((ROOT/p).stat().st_size for p in NEW.values()),
      cpu_seconds=time.process_time()-cpu,wall_seconds=time.perf_counter()-wall)
    assert result["cpu_seconds"]<25
    return result
if __name__=="__main__":
    data=collect()
    print(json.dumps(data,ensure_ascii=False,indent=2))
