"""A ranked first-order Horn presentation of exact ordinary H_Q/G derivability."""
from pathlib import Path
from collections import Counter
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import ordinary_q_checker as q

# Leaves written as lowercase string variables in clauses. All object symbols
# and all judgment symbols are ranked constructors in one universal tree sort.
ARITY={"O":0,"L":1,"R":1,"Z":0,"V":1,"S":1,"A":2,"M":2,
       "F":0,"E":2,"I":2,"Q":2,"Th":1,"Ne":2,"NT":2,"NF":2,"ST":4,"SF":4}
def t(tag,*children):
    assert tag in ARITY and len(children)==ARITY[tag]
    return (tag,*children)
O,Z,F=[t(x) for x in ("O","Z","F")]
def num(n):
    if n==0: return O
    tag="L" if n%2 else "R"
    return t(tag,num((n-1)//2))
def obj(a):
    tag=a[0]
    if tag=="v": return t("V",num(a[1]))
    if tag=="q": return t("Q",num(a[1]),obj(a[2]))
    sym={"z":"Z","s":"S","+":"A","*":"M","f":"F","e":"E","i":"I"}[tag]
    return t(sym,*(obj(c) for c in a[1:]))
def u(tag): return lambda *c:t(tag,*c)
L,R,V,S,A,M,E,I,Q,Th,Ne,NT,NF,ST,SF=map(u,("L","R","V","S","A","M","E","I","Q","Th","Ne","NT","NF","ST","SF"))
a,b,c,x,y,v,w,h,g,k="a b c x y v w h g k".split()
RULES=[]
def put(name,con,*prem): RULES.append((name,con,prem))
put("K",Th(I(a,I(b,a))))
put("S",Th(I(I(a,I(b,c)),I(I(a,b),I(a,c)))))
put("Peirce",Th(I(I(I(a,b),a),a)))
put("EF",Th(I(F,a)))
put("UI",Th(I(Q(x,a),b)),SF(x,v,a,b))
put("QK",Th(I(Q(x,I(a,b)),I(Q(x,a),Q(x,b)))))
put("V",Th(I(a,Q(x,a))),NF(x,a))
for j,data in enumerate(q.EQ_AXIOMS): put(f"EQ{j}",Th(obj(data)))
for j,data in enumerate(q.Q_AXIOMS): put(f"Q{j}",Th(obj(data)))
put("MP",Th(b),Th(I(a,b)),Th(a))
put("GEN",Th(Q(x,a)),Th(a))
put("neq-OL",Ne(O,L(a)));put("neq-OR",Ne(O,R(a)))
put("neq-LO",Ne(L(a),O));put("neq-RO",Ne(R(a),O))
put("neq-LR",Ne(L(a),R(b)));put("neq-RL",Ne(R(a),L(b)))
for tag in (L,R): put("neq-"+tag(a)[0],Ne(tag(a),tag(b)),Ne(a,b))
put("nt-Z",NT(x,Z));put("nt-V",NT(x,V(y)),Ne(x,y))
put("nt-S",NT(x,S(a)),NT(x,a))
for tag in (A,M): put("nt-"+tag(a,b)[0],NT(x,tag(a,b)),NT(x,a),NT(x,b))
put("nf-F",NF(x,F))
put("nf-E",NF(x,E(a,b)),NT(x,a),NT(x,b))
put("nf-I",NF(x,I(a,b)),NF(x,a),NF(x,b))
put("nf-block",NF(x,Q(x,a)));put("nf-desc",NF(x,Q(y,a)),NF(x,a))
put("st-hit",ST(x,v,V(x),v))
put("st-vac",ST(x,v,a,a),NT(x,a))
put("st-S",ST(x,v,S(a),S(b)),ST(x,v,a,b))
for tag in (A,M):
    put("st-"+tag(a,b)[0],ST(x,v,tag(a,b),tag(c,w)),ST(x,v,a,c),ST(x,v,b,w))
put("sf-vac",SF(x,v,a,a),NF(x,a))
put("sf-E",SF(x,v,E(a,b),E(c,w)),ST(x,v,a,c),ST(x,v,b,w))
put("sf-I",SF(x,v,I(a,b),I(c,w)),SF(x,v,a,c),SF(x,v,b,w))
put("sf-Q",SF(x,v,Q(y,a),Q(y,b)),Ne(x,y),NT(y,v),SF(x,v,a,b))

def matches(rule,con,prem):
    _,pattern,subgoals=rule
    if len(prem)!=len(subgoals): return False
    env={}
    todo=list(zip((pattern,*subgoals),(con,*prem)))
    while todo:
        a,b=todo.pop()
        if isinstance(a,str):
            if a in env and env[a]!=b: return False
            env[a]=b
        elif not isinstance(b,tuple) or len(a)!=len(b) or a[0]!=b[0]:
            return False
        else:
            todo.extend(zip(a[1:],b[1:]))
    return True

def check(cert,refutation=True):
    old=[]
    for rule,con,refs in cert:
        if not 0<=rule<len(RULES) or any(not 0<=i<len(old) for i in refs): return False
        if not matches(RULES[rule],con,[old[i] for i in refs]): return False
        old.append(con)
    return bool(old) and (not refutation or old[-1]==Th(F))
