"""Count fully expanded prefix trees in an explicit two-sort or untyped format.
The payload is a genuine packed template ROM, not a transition table.
"""
from pathlib import Path
from hashlib import sha256
import json

ROOT = Path(__file__).parent
# All tokens have four bits. Quantifiers carry a separate slot operand.
# Bound/free slots are explicit, type determined by their declarations.
TOK = ["v0","v1","v2","v3","v4","pair","eq","mem","not","and","imp",
       "iff","all","ex","hole","end"]
ARITY = dict(zip(TOK,[0,0,0,0,0,2,2,2,1,2,2,2,2,2,1,0]))
def f(op,*args): return (op,*args)
x,y,z,w,a=map(lambda i:f("v"+str(i)),range(5))
def pair(x,y): return f("pair",x,y)
def eq(x,y): return f("eq",x,y)
def neq(x,y): return f("not",eq(x,y))
def mem(x,y): return f("mem",x,y)
def conj(x,y): return f("and",x,y)
def imp(x,y): return f("imp",x,y)
def iff(x,y): return f("iff",x,y)
def all_(v,q): return f("all",v,q)
def ex(v,q): return f("ex",v,q)
def restrict(v,q): return all_(v,imp(num(v),q))
def num(v): return neq(pair(v,v),v)
def hit(s,v): return neq(pair(s,v),s)
def close(vs,q):
    for v in reversed(vs): q=all_(v,q)
    return q
def rc(vs,q):
    for v in reversed(vs): q=restrict(v,q)
    return q
hole=f("hole",x)
typed=[
    ex(x,ex(y,neq(x,y))),
    close([x,y,z,w],imp(eq(pair(x,y),pair(z,w)),conj(eq(x,z),eq(y,w)))),
    ex(a,all_(x,iff(mem(x,a),hole)))]
untyped=[
    ex(x,num(x)),
    rc([x,y],num(pair(x,y))),
    rc([x,y,z,w],imp(eq(pair(x,y),pair(z,w)),conj(eq(x,z),eq(y,w)))),
    ex(a,restrict(x,iff(hit(a,x),hole)))]
def tokens(tree):
    op,*children=tree
    assert len(children)==ARITY[op]
    return [TOK.index(op)]+[t for c in children for t in tokens(c)]
def parse(seq,i):
    op=TOK[seq[i]]; i+=1
    args=[]
    for _ in range(ARITY[op]):
        v,i=parse(seq,i);args.append(v)
    return (op,*args),i
def build(name,rows):
    program=[t for row in rows for t in tokens(row)+[15]]
    bits="".join(format(t,"04b") for t in program)
    data=int(bits+"0"*((-len(bits))%8),2).to_bytes((len(bits)+7)//8,"big")
    recovered="".join(format(b,"08b") for b in data)
    seq=[int(recovered[i:i+4],2) for i in range(0,len(bits),4)]
    at=0
    for expected in rows:
        parsed,at=parse(seq,at)
        assert parsed==expected and seq[at]==15
        at+=1
    assert at==len(seq) and not int("0"+recovered[len(bits):],2)
    (ROOT/(name+".rom")).write_bytes(data)
    return {"row_nodes":[len(tokens(row)) for row in rows],"bits_with_stops":len(bits),
            "padded_bytes":len(data),"sha256":sha256(data).hexdigest()}
# Pure membership variant. a is the bound, x,y its elements, z their pair,
# w the member tested in the pair. Encode disjunction by not(A) -> B.
E=[all_(x,all_(y,imp(all_(z,iff(mem(z,x),mem(z,y))),eq(x,y)))),
   ex(a,conj(ex(x,conj(mem(x,a),ex(y,conj(mem(y,a),neq(x,y))))),
             all_(x,imp(mem(x,a),all_(y,imp(mem(y,a),
                 ex(z,conj(mem(z,a),all_(w,iff(mem(w,z),
                    imp(f("not",eq(w,x)),eq(w,y)))))))))))),
   all_(y,ex(a,all_(x,iff(mem(x,a),conj(mem(x,y),hole)))))]
# Smaller seed: a non-self-member and its singleton are different individuals.
seedsmall=ex(x,conj(mem(x,a),f("not",mem(x,x))))
smallbound=ex(a,conj(seedsmall,E[1][2][2]))
Eshort=[E[0],smallbound,E[2]]
out={k:build(k,v) for k,v in [("pair2",typed),("app1",untyped),("membership",E),("membership_seed",Eshort),("membership_multicode",Eshort[1:])]}
(ROOT/"measurements.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out))
