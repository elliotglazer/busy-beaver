"""Independent fixtures against the archived ordinary field checker."""
from pathlib import Path
import argparse,hashlib,importlib.util,json,random,sys
from ordinary_q_input_verifier import verify_fields,verify_code
BASE=Path(__file__).resolve().parent.parent
ap=argparse.ArgumentParser()
ap.add_argument("--reference",type=Path,default=BASE/"busy-beaver-release/research-notes/k215-optimization/lanes/logical-basis/bb195-metatheory/ordinary-q-flat-verifier.py")
args=ap.parse_args()
expected="25ad17631deb177a4f53f0c2a6850d8843b66bafb217e2dbfe5d6535b7fb3284"
assert hashlib.sha256(args.reference.read_bytes()).hexdigest()==expected
spec=importlib.util.spec_from_file_location("ordinary_g_reference",args.reference)
g=importlib.util.module_from_spec(spec);sys.modules[spec.name]=g;spec.loader.exec_module(g)
def pack(fs):
    def ga(v):
        s=bin(v)[2:];return "0"*(len(s)-1)+s
    return int("1"+ga(len(fs)+1)+"".join(ga(v+1) for v in fs),2)
def ref(fs):
    try: g.verify_fields(fs,False,g.Limits(fields=1000000,field_bits=65536,depth=100,work=10000000));return True
    except g.Invalid: return False
counts={"valid_prefixes":0,"mutations":0,"gamma_checks":0,"deep_checks":0}
fixtures=[]
for rule,bank in ((7,g.EQ_AXIOMS),(8,g.Q_AXIOMS)):
    for i,a in enumerate(bank): fixtures.append(g.fields([(rule,a,(i,))]))
for x in (0,1,7,255,1<<256):
    a=g.Eq(g.V(x),g.V(x)); b=g.Q(x,a); c=g.I(a,b)
    roots=[
      (0,g.I(a,g.I(b,a)),()),
      (1,g.I(g.I(a,g.I(b,c)),g.I(g.I(a,b),g.I(a,c))),()),
      (2,g.I(g.I(g.I(a,b),a),a),()),
      (3,g.I(g.F,a),()),
      (5,g.I(g.Q(x,g.I(a,b)),g.I(g.Q(x,a),g.Q(x,b))),()),
      (6,g.I(b,g.Q(x,b)),()),
    ]
    for row in roots: fixtures.append(g.fields([row]))
    for t in (g.Z,g.V(x),g.Su(g.V(x)),g.Add(g.V(x),g.V(3))):
        tf=g.term_tokens(t)
        fixtures.append(g.fields([(4,g.I(g.Q(x,a),g.Eq(t,t)),(len(tf),*tf))]))
    aa=g.I(a,a);k1=g.I(a,aa);k2=g.I(a,g.I(aa,a))
    s=g.I(k2,g.I(k1,aa))
    rows=[(0,k1,()),(0,k2,()),(1,s,()),(9,g.I(k1,aa),(2,1)),(9,aa,(3,0)),(10,g.Q(x,aa),(4,x))]
    fixtures.append(g.fields(rows))
# Vacuous substitution across a binder equal to a replacement label is legal.
a=g.Q(1,g.Eq(g.V(1),g.V(1))); tf=g.term_tokens(g.V(1))
fixtures.append(g.fields([(4,g.I(g.Q(0,a),a),(len(tf),*tf))]))
for fs in fixtures:
    assert ref(fs) and verify_fields(fs,False)
    p=pack(fs);assert verify_code(p,False)
    assert not verify_code(p) # All fixtures are consistent-theory prefixes.
    counts["valid_prefixes"]+=1;counts["gamma_checks"]+=1
rng=random.Random(271127)
for _ in range(1500):
    fs=list(rng.choice(fixtures))
    pos=rng.randrange(len(fs))
    fs[pos]=rng.choice((0,1,2,3,4,5,10,1000))
    assert verify_fields(fs,False)==ref(fs)
    assert verify_code(pack(fs),False)==ref(fs)
    counts["mutations"]+=1
# Explicit capture, malformed blocks, invalid references.
a=g.Q(1,g.Eq(g.V(0),g.V(1)))
bad=g.fields([(4,g.I(g.Q(0,a),g.Q(1,g.Eq(g.V(1),g.V(1)))),(2,0,1))])
assert not verify_fields(bad,False)
for fs in ([],[0],[10**100],[-1],[True],[1,1,10],[1,4,10,1,0,0]):
    assert not verify_fields(fs,False)
# A genuine five-line proof with 1100 nested binders; no host recursion.
A=[3,0]*1100+[1,0,0,0,0]
def I(a,b):return [2]+a+b
aa=I(A,A);k1=I(A,aa);k2=I(A,I(aa,A));s=I(k2,I(k1,aa))
def row(rule,formula,ann):
    r=[rule,len(formula)]+formula+[len(ann)]+ann
    return [len(r)]+r
fs=[5]+row(0,k1,[])+row(0,k2,[])+row(1,s,[])+row(9,I(k1,aa),[2,1])+row(9,aa,[3,0])
assert verify_fields(fs,False)
assert verify_code(pack(fs),False)
assert not verify_fields(fs)
counts["deep_checks"]+=1
print(json.dumps({"status":"PASS","scope":"Uncapped iterative syntax checker; no binary table or formal B proof emitted",
 "counts":counts,"deep_field_count":len(fs),"source_sha256":hashlib.sha256((Path(__file__).parent/"ordinary_q_input_verifier.py").read_bytes()).hexdigest(),"reference_sha256":expected},indent=2))
