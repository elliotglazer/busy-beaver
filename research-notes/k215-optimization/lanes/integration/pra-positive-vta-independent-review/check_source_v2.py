"""Independent bounded source diagnostics. No producer imports or native replay.
Manual mathematical review is in review.txt. This script checks fixed constants,
source-token identity, interfaces, small syntax controls and polynomial bounds.
"""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import ast, hashlib, json, re, time, sys
START=time.monotonic()
ROOT=Path(__file__).resolve().parents[3]
HERE=Path(__file__).resolve().parent
INPUTS={}
def read(path,pin=None):
    raw=(ROOT/path).read_bytes()
    assert len(raw)<3*1024*1024,(path,'artifact cap')
    digest=hashlib.sha256(raw).hexdigest()
    if pin is not None: assert digest==pin,(path,'pin')
    INPUTS[path]={'sha256':digest,'bytes':len(raw)}
    return raw
P='lanes/integration/pra-proof-translation-technique-review/'
read(P+'pra-positive-vta-corollary.txt','d3792cfe61e1ff759078d713df5ba9e6b6dd327c1d3e4b9002304761d6f8fe9b')
for p in [P+'fixed-library-instantiation-append-lemma.txt',P+'vta-simultaneous-induction-contracts.txt',
 'lanes/q-machine/viable-alternative/positive-native-compiler-composite-statement.txt',
 'lanes/q-machine/viable-alternative/positive-native-compiler-q218-transfer.txt',
 'lanes/q-machine/viable-alternative/bounded-native-driver-history.txt',
 'lanes/q-machine/viable-alternative/positive-recursive-driver-all-input-review.txt',
 'lanes/equality-seed/full-q-n-calculus/positive-raw-common-radix-intake.txt',
 'lanes/equality-seed/full-q-n-calculus/bounded-retained-syntax-queries.txt',
 'lanes/equality-seed/full-q-n-calculus/positive-parse-retained-ast-interface.txt',
 'lanes/k-schema/viable-alternative/capture-safe-substitution-bounded-history.txt',
 'lanes/logical-basis/bb195-metatheory/packed-native-proof-delta0.txt',
 'lanes/logical-basis/bb195-metatheory/uniform-native-emitter-delta0.txt',
 'lanes/logical-basis/bb195-metatheory/uniform-emitter-packet-bound-addendum.txt',
 'lanes/logical-basis/bb195-metatheory/bounded-scan-existence-from-omega1.txt',
 'lanes/logical-basis/bb195-metatheory/q218-source-kind-map-proof.txt',
 'lanes/equality-seed/full-q-n-calculus/review_native_implication_transport.py',
 'lanes/logical-basis/bb195-metatheory/check-native-library-q218.py']:
    read(p)
exp=read('lanes/bb196-lean-weak-theory/reference/vendor__Foundation__Foundation__FirstOrder__Arithmetic__Exponential__Exp.lean','16b0e560464126d33d6a140fa2853c27834e281885e4b5bb97db1f42528a6082').decode('utf-8')
log=read('lanes/bb196-lean-weak-theory/reference/vendor__Foundation__Foundation__FirstOrder__Arithmetic__Exponential__Log.lean','0e334f86caddb1eb205909738096e73d9ec80a2c9b57f8c7469086f0da9be5d5').decode('utf-8')
assert all(exp.index(x)<exp.index('section ISigma1') for x in ['def _root_.FFL.FirstOrder.Arithmetic.exponentialDef','lemma exponential_zero_one','lemma exponential_succ_mul_two','protected lemma uniq'])
assert log.index('Arithmetic.logDef')<log.index('section ISigma1')
read('lanes/bb196-lean-weak-theory/_OmegaProbe.lean','45b84f9026a35e088aecb8c2eb088deec4cd89327fed1c5977ac0eb9ea18f59e')
old=json.loads(read('lanes/k-schema/viable-alternative/native-r-only-local-library.json','89932d741645a2add40089d7e10039f0d08b498d9441a0e5c617f74a777444f0'))
lib=json.loads(read('lanes/logical-basis/bb195-metatheory/native-r-only-library-q218.json','3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'))
lib97=json.loads(read('lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'))
assert lib97['terms'][:len(lib['terms'])]==lib['terms']
assert lib97['templates'][:95]==lib['templates'] and len(lib['templates'])==95
assert len(lib97['terms'])<50000
mp=json.loads(read('lanes/logical-basis/bb195-metatheory/q218-source-kind-map.json','b066b5542b29cda6f0e2d904d9f50ca0b8c11adc6d4178b8eced6c11a6f84cce'))
# Canonical hashes avoid materializing expanded numeric expression trees.
def signatures(c):
    out=[]
    for i,t in enumerate(c['terms']):
        if t[0] in ('VAR','NUM'): item=t
        else:
            assert t[0] in ('I','Q','R','E') and 0<=t[1]<i and 0<=t[2]<i
            item=[t[0],out[t[1]],out[t[2]]]
        out.append(hashlib.sha256(json.dumps(item,separators=(',',':')).encode()).hexdigest())
    return out
so,sn=signatures(old),signatures(lib)
for entry in mp['map']:
    a,b=old['templates'][entry['old_id']],lib['templates'][entry['new_id']]
    assert a['name']==b['name']==entry['name']
    assert [so[x] for x in a['parameters']]==[sn[x] for x in b['parameters']]
    assert so[a['output']]==sn[b['output']]
    for key in ('guards','disequalities'):
        assert [[so[x] for x in p] for p in a.get(key,[])]==[[sn[x] for x in p] for p in b.get(key,[])]
assert len(mp['map'])==92
# Independent max-plus depth/count recurrences. These are not rule-validity replay.
def union(*profiles):
    out={}
    for p in profiles:
        for k,v in p.items(): out[k]=max(out.get(k,-1),v)
    return out
prof=[]; nums=[]
for i,t in enumerate(lib['terms']):
    if t[0]=='VAR': prof.append({i:0})
    elif t[0]=='NUM':prof.append({None:0});nums.append(t[1])
    else:prof.append({k:v+1 for k,v in union(prof[t[1]],prof[t[2]]).items()})
counts={}; profiles={}; rules=Counter()
for s in lib['templates']:
    sizes=[]; whole=union(prof[s['output']],*(prof[x] for pair in s.get('guards',[])+s.get('disequalities',[]) for x in pair))
    for i,row in enumerate(s['proof']):
        op,args=row['rule'],row['args'];rules[op]+=1
        p=prof[row['formula']]
        if op=='CALL':
            name,actual,_=args; child=next(t for t in lib['templates'] if t['name']==name)
            mapping=dict(zip(child['parameters'],actual)); transformed={}
            for k,d in profiles[name].items():
                actual_profile={None:0} if k is None else prof[mapping[k]]
                transformed=union(transformed,{v:d+e for v,e in actual_profile.items()})
            p=union(p,transformed,*(prof[x] for x in actual));n=counts[name]
        elif op=='MP':
            assert all(0<=x<i for x in args);n=1+sum(sizes[x] for x in args)
        elif op=='GEN':
            assert 0<=args[1]<i;n=1+sizes[args[1]];p=union(p,prof[args[0]])
        else:
            assert op in ('R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218')
            n=1;p=union(p,*(prof[x] for x in (args[:4] if op=='R8' else args)))
        sizes.append(n);whole=union(whole,p)
    counts[s['name']]=sizes[s['endpoint']];profiles[s['name']]=whole
assert max(counts.values())==6303316
assert max(d for p in profiles.values() for d in p.values())==52
assert max(nums)==1
# Read the actual driver AST but never import it.
driver=read('lanes/k-schema/viable-alternative/build_native_recursive_example.py','03b85864995b80f6248d2ae93c03b2bc5b3f4ea2aa587be18bf1f2ce9fddb5b3').decode()
tree=ast.parse(driver);names=set();marks=set()
for node in ast.walk(tree):
    if isinstance(node,ast.Call) and isinstance(node.func,ast.Name) and node.args and isinstance(node.args[0],ast.Constant):
        if node.func.id=='call':names.add(node.args[0].value)
        if node.func.id=='mark':marks.add(node.args[0].value)
names.update('rAtom'+p+d for p in ('First','Second','Diagonal') for d in ('Forward','Reverse'))
names.update(('step11','peirce','composition'))
byname={s['name']:s for s in lib['templates']}
for name in names: assert not byname[name]['guards']
neq={name:len(byname[name].get('disequalities',[])) for name in sorted(names) if byname[name].get('disequalities')}
assert neq=={'primitiveEqualityForallLift':2,'primitiveMembershipVacuity':2}
assert len(marks)==11 # Three dynamic atom branch names replace one dynamic mark.
# Literal Q218 source-word comparison, independently decoded from Program.lean macros.
program=read('lanes/formula-encoding/pa196-backend/upstream/PA196/Program.lean','8c7c6c6884ecbb8f56e893404bb81162db15ef3dd6fd3212881a93994d63d872').decode('utf-8')
words={}
for name,rhs in re.findall(r'^def (\w+) : Tree := \.node (.+)$',program,re.M):
    toks=re.findall(r'\(\.leaf \(\.(?:inc|dec|breakTo|continueTo) \d+\)\)|\(\.leaf \(\.halt\)\)|\b(?:node|x)\d+\b',rhs)
    assert len(toks)==2
    out=[]
    for token in toks:
        if token in words:out.extend(words[token]);continue
        m=re.fullmatch(r'\(\.leaf \(\.(inc|dec|breakTo|continueTo|halt)(?: (\d+))?\)\)',token);assert m
        out.append(({'inc':'CI','dec':'CD','breakTo':'CB','continueTo':'CC','halt':'CH'}[m[1]],None if m[2] is None else int(m[2])))
    words[name]=tuple(out)
mac={k:words[v] for k,v in {'a':'node58','b':'node55','c':'node70','I':'node65','Z':'node49'}.items()}
mac['F']=mac['Z']+(('CI',1),)
for n,k in enumerate(('R','Q','E'),1):mac[k]=mac['I']+(('CI',1),)*n
source=json.loads(read('lanes/q-machine/viable-alternative/q-full218/source.sites.json','70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'))
I=lambda a,b:('I',a,b)
Q=lambda a,b:('Q',a,b)
R=lambda a,b:('R',a,b)
E=lambda a,b:('E',a,b)
N=lambda a:I(a,'F')
And=lambda a,b:N(I(a,N(b)))
Ex=lambda a,b:N(Q(a,N(b)))
a,b,c='a','b','c';z,t=E(a,b),R(a,b);X,Y,Z=R(z,t),R(a,t),E(t,b)
C=Ex(z,Q(t,And(I(I(Y,Z),X),I(X,I(Y,Z)))))
Ev=I(E(a,b),Q(c,E(a,b)));Mv=I(R(a,b),Q(c,R(a,b)))
gate=N(I(C,I(Ev,N(Mv))))
oldgate=N(I(Ev,I(Mv,N(C))))
def postfix(f):
    if isinstance(f,str):return [f]
    k,a,b=f
    if k=='Q':a,b=b,a
    return postfix(a)+postfix(b)+[k]
def word(f):return tuple(x for k in postfix(f) for x in mac[k])
actual=tuple((op,r) for _,op,r in source[2449:4548])
assert word(gate)==actual and word(oldgate)!=actual
assert word(I(E(a,b),E(b,a)))==tuple((op,r) for _,op,r in source[2258:2449])
# Uniform bound certificates: positivity of coefficients after b=2+t proves all b>=2.
def add(a,b):
    return [ (a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b))) ]
def scale(a,k):return [k*x for x in a]
def mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out
B=[2,1];BP=[3,1]
def power(a,n):
    r=[1]
    for _ in range(n):r=mul(r,a)
    return r
b2=power(B,2);bp2=power(BP,2)
q0=add(add(scale(b2,4),scale(B,14)),[11])
source_width=scale(bp2,2**58);wp=scale(bp2,2**111)
ns=scale(b2,168);np=scale(ns,6303316)
env=scale(power(BP,8),2**160)
bounds={
 'common_radix':add(scale(b2,14),scale(q0,-1)),
 'native_row_count':add(scale(b2,2**31),scale(np,-1)),
 'primitive_width':add(wp,scale(add(source_width,[3]),-(2**52))),
 'exact_packet_power':add(env,scale(mul(wp,add([4],scale(np,12))),-1)),
 'emitter_all_arrays':add(env,scale(add(scale(mul(wp,add(add(np,ns),[6303317])),32),scale(mul(source_width,ns),16)),-1)),
 'outer_resource':add(scale(power(B,8),2**704),scale(env,-1)),
 'scheduler_states':add(scale(power(BP,5),2**14),scale(mul(add(mul(scale(b2,6),add(scale(B,32),[28])),[2]),scale(bp2,32)),-1)),
 'scheduler_history':add(scale(power(BP,7),2**18),scale(mul(add(scale(b2,6),[1]),scale(power(BP,5),2**14)),-1))}
for name,p in bounds.items():assert p[0]>0 and all(x>=0 for x in p),(name,p)
# Small independent syntax controls. No native proofs are generated.
def labels(A):
    if A[0]=='F':return set()
    if A[0]=='R':return set(A[1:])
    if A[0]=='I':return labels(A[1])|labels(A[2])
    return {A[1]}|labels(A[2])
def fv(A):
    if A[0]=='F':return set()
    if A[0]=='R':return set(A[1:])
    if A[0]=='I':return fv(A[1])|fv(A[2])
    return fv(A[2])-{A[1]}
def subst(A,x,y):
    if x==y or A[0]=='F':return A
    if A[0]=='R':return ('R',*(y if k==x else k for k in A[1:]))
    if A[0]=='I':return ('I',subst(A[1],x,y),subst(A[2],x,y))
    z,C=A[1:]
    if z==x or x not in fv(C):return A
    if z!=y:return ('Q',z,subst(C,x,y))
    w=1+max({x,y}|labels(C))
    return ('Q',w,subst(subst(C,y,w),x,y))
controls=[]
A=('Q',2,('Q',2,('R',1,2)))
assert subst(A,1,2)==('Q',3,('Q',3,('R',2,3)));controls.append('scope_local_fresh_reuse')
A=('Q',2,('I',('R',1,2),('Q',4,('R',1,2))))
assert subst(A,1,2)[1]==5;controls.append('bound_only_label_in_Labs')
A=('Q',1,('R',1,2));assert subst(A,1,2)==A;controls.append('shadowing')
A=('R',1,1);assert subst(A,1,2)==('R',2,2);controls.append('simultaneous_diagonal_atom')
A=('R',1,2);assert subst(subst(A,1,2),2,1)!=A;controls.append('inverse_substitution_is_not_assumed')
for A in [('F',),('R',1,2),('Q',2,('R',1,2)),('I',('Q',1,('R',1,2)),('R',3,1))]:
    for x in (1,2,3):
        for y in (1,2,3):
            assert fv(subst(A,x,y))==(fv(A)-{x})|({y} if x in fv(A) else set())
controls.append('FV_law_36_cases')
def choose(B,ok):
    s=B
    for k in range(B):
        if s>=B and ok(k):s=k
    return s if s<B else 0
for B in range(1,9):
    for mask in range(1<<(B-1)):
        good=lambda q:0<q<B and bool(mask&(1<<(q-1)))
        answer=choose(B,good);hits=[q for q in range(B) if good(q)]
        assert answer==(hits[0] if hits else 0)
controls.extend(['selector_zero_failure','selector_strict_upper_bound','selector_last_possible_witness','Q219_gate_rejected'])
seconds=time.monotonic()-START
assert seconds<25
result={'status':'SOURCE_DIAGNOSTICS_PASS_NOT_NATIVE_REPLAY','seconds':seconds,'inputs':INPUTS,
 'library':{'templates':95,'terms':len(lib['terms']),'maximum_endpoint_tree_rows':max(counts.values()),'maximum_numeric_depth':52,'maximum_NUM':max(nums),'old_interfaces_compared':92,'native97_prefix_exact':True,'driver_interfaces_checked':len(names),'caller_disequalities':neq,'rules_seen':dict(rules)},
 'gate':{'source_interval':[2449,4548],'expected_order':['theory','Ev','Mv'],'literal_macro_word_equal':True,'old_gate_word_rejected':True},
 'uniform_polynomial_inequalities':{k:{'shift':'b=2+t','degree':len(v)-1,'all_coefficients_nonnegative':True,'constant_positive':True} for k,v in bounds.items()},
 'small_diagnostic_controls':controls,'scope':{'native_proof_replay':False,'producer_imports':False,'proof_packet_generation':False,'PRA_kernel_check':False},
 'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
out=HERE/'source-check-v2.json'
if '--check-only' not in sys.argv:
    assert not out.exists();out.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps({'status':result['status'],'seconds':seconds,'script_sha256':result['script_sha256'],'read_only': '--check-only' in sys.argv,'inputs':len(INPUTS),'controls':len(controls)},indent=2))
