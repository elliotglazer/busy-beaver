"""Check the finite proof templates for Section 3 of LT162.tex.

Run python -B verify_translation.py /path/to/lt-bb162 LT164-evidence.zip
with assertions enabled. No code from the two releases is executed.

Treat the images of nonzero inputs as arbitrary positive symbols, keeping
point and label images separate. Check the four zero/nonzero patterns of
a,b. The c parameter is always positive. This checks the local translation
identities and the finite row-1 derivation, not the induction over proofs.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import sys
import zipfile

if not __debug__:
    raise RuntimeError("Please enable assertions.")
src = Path(sys.argv[1])
program = (src/"word.txt").read_bytes().replace(b"\r\n",b"\n")
assert sha256(program).hexdigest() == "63c5aa05cf2756178d171b060c616bce4124ffbfe2499234d416254be80795ce"
archive = Path(sys.argv[2])
assert sha256(archive.read_bytes()).hexdigest() == "9a7140f4893cac58d842146e26c8ef59daf54d516b7e2e52b5b6a02567aee825"
with zipfile.ZipFile(archive) as f:
    member, = [n for n in f.namelist() if n.endswith("micro/challenge/qc0-164/word.txt")]
    old = f.read(member).decode("ascii").splitlines()
new = program.decode("ascii").splitlines()

def I(x,y): return 0 if x == y == 0 else ("I",x,y)
def E(x,y): return 1 if x == y == 0 else ("E",x,y)
def at(f,x): return I(x,f)
def S(x): return at(1,x)
def H(x): return E(0,x)
def T(x): return I(x,0)
def hh(c): return at(T(c),0)
def V(x): return at(T(1),E(x,0))

e = V(0)
identity = I(H(e),T(1))
alias = I(0,identity)
d = I(1,alias)
def K(y): return I(E(identity,H(y)),d)

def parse(rows,i,a,b,c):
    assert c != 0 and (i != 11 or a != 0)
    env = dict(A=a,B=b,C=c,Z=0)
    stack = []
    for token in rows[i-1]:
        if token in env:
            stack.append(env[token])
        elif token == "*":
            y,x = stack.pop(),stack.pop()
            stack.append(I(x,y))
        else:
            assert token == "+"
            t = stack.pop()
            if t == 0:
                stack.append(1)
            else:
                op,x,y = t
                assert op == "I"
                stack.append(E(x,y))
    value, = stack
    return value

@lru_cache(None)
def tr(term,kind):
    if term in (0,1):
        return term
    if isinstance(term,str):
        assert term in ("a","b","c") and kind in ("l","p")
        return kind+term
    op,x,y = term
    if kind == "f":
        if op == "I": return I(tr(x,"p"),tr(y,"p"))
        return E(tr(x,"f"),tr(y,"f"))
    if kind == "p":
        if op == "I": return I(tr(x,"p"),tr(y,"l"))
        return E(tr(x,"p"),tr(y,"p"))
    assert kind == "l"
    if op == "I": return I(tr(x,"l"),tr(y,"l"))
    if x == 0: return H(tr(y,"p"))
    if y == 0: return K(hh(tr(x,"l")))
    return E(tr(x,"l"),tr(y,"l"))

# Proof object format: (value, kind, parameters/earlier line numbers).
proof = []

def emit(value,kind,data):
    proof.append((value,kind,data))
    return len(proof)-1

def row(i,a=0,b=0,c=1):
    return emit(parse(new,i,a,b,c),"row",(i,a,b,c))

def detach(imp,ant):
    tag,x,y = proof[imp][0]
    assert tag == "E" and proof[ant][0] == x
    return emit(y,"mp",(imp,ant))

def sides(line):
    tag,x,y = proof[line][0]
    assert tag == "I"
    return x,y

def refl(x):
    ax = row(6,a=1,b=x)
    return detach(detach(row(5,a=x,b=x,c=V(x)),ax),ax)

def flip(line):
    x,y = sides(line)
    assert 0 not in (x,y)
    return detach(detach(row(5,a=x,b=y,c=x),line),refl(x))

def chain(left,*others):
    for right in others:
        x,y = sides(left)
        middle,z = sides(right)
        assert middle == y and 0 not in (x,y,z)
        left = detach(detach(row(5,a=z,b=x,c=y),flip(left)),right)
    return left

def apply(label,line):
    x,y = sides(line)
    assert 0 not in (x,y)
    return detach(row(2,a=label,b=y,c=x),line)

def section(z,line):
    x,y = sides(line)
    return detach(row(7,c=x,b=z,a=y),line)

def first(line,z):
    x,y = sides(line)
    assert 0 not in (x,y,z)
    return chain(section(x,refl(z)),apply(H(z),line),flip(section(y,refl(z))))

def second(z,line):
    x,y = sides(line)
    assert 0 not in (z,x,y)
    return chain(section(z,refl(x)),flip(section(z,line)))

def identity_proof(x):
    return chain(row(8,c=T(1),a=H(e),b=x),
                 apply(T(1),flip(section(x,row(6,a=1,b=0)))),
                 row(6,a=1,b=x))

def decoder_proof(x):
    return chain(row(8,c=alias,a=1,b=x),row(8,c=identity,a=0,b=S(x)),
                 identity_proof(at(0,S(x))))

def constant(x,y):
    assert x != 0 and y != 0
    p = E(x,E(x,y))
    z = E(identity,H(y))
    first_step = first(identity_proof(x),at(H(y),x))
    second_step = second(x,flip(section(x,refl(y))))
    step = chain(flip(row(11,a=identity,c=H(y),b=x)),first_step,second_step)
    result = chain(row(8,c=d,a=z,b=x),apply(d,step),decoder_proof(p),flip(row(4,a=x,b=y)))
    assert sides(result) == (at(K(y),x),y)
    return result

def gate(x,b,f):
    eq = constant(x,hh(f))
    # Translate the witness occurrence on the left and undo the
    # replacement in the second slot of D on the right.
    left = apply(f,eq)
    inner = apply(f,apply(1,eq))
    p = E(at(f,0),at(f,b))
    right = apply(0,apply(1,first(inner,p)))
    return chain(left,row(1,c=f,b=b),flip(right))

def replay(prf):
    # Replay uses only literal target rows and detachment.
    for k,(value,kind,info) in enumerate(prf):
        if kind == "row":
            assert parse(new,*info) == value
        else:
            imp,ant = info
            assert kind == "mp" and 0 <= imp < k and 0 <= ant < k
            assert prf[imp][0] == E(prf[ant][0],value)

substitutions = ["-pl","lpp","pp-","pp-","ppp","lp-","ppp","lpl","ppp","ppl","lpl"]
checks = Counter()
assert tr(0,"f") == 0 and tr(I(0,1),"f") == I(0,1)
for a in (0,"a"):
    for b in (0,"b"):
        c = "c"
        for r,spec in enumerate(substitutions,start=1):
            if a == 0 and r == 11:
                continue
            image = tr(parse(old,r,a,b,c),"f")
            if r == 1:
                proof.clear()
                line = gate(tr(c,"p"),tr(b,"p"),tr(c,"l"))
                replay(proof)
                assert image == proof[line][0]
                checks["gate"] += 1
            else:
                inputs = [tr(t,k) if k != "-" else default
                          for t,k,default in zip([a,b,c],spec,[0,0,1])]
                assert image == parse(new,r,*inputs), (r,a,b)
                checks["literal"] += 1
assert checks == {"gate":4,"literal":38}
print("All guarded substitution patterns verified:",dict(checks))
print("Each translated row-1 proof has",len(proof),"lines:",dict(Counter(k for v,k,a in proof)))
print("Seed and alarm unchanged. Uniformity and size bounds use the paper's induction.")
