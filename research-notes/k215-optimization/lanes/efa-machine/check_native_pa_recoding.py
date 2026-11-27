"""Independent schema/target review for the proposed native-PA EFA emitter.

This checks the formula proposal only. It does not claim that an as-yet
uninspected source file emits these formulas or prove a physical simulation.
"""
from pathlib import Path
import hashlib,itertools,json,sys
sys.dont_write_bytecode=True
import efa_sum as old

HERE=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(HERE/'efa_sum.py')=='47a59d3ae81d046ea9a18a3f1aaa503ff1c9d5d75659c8643eb653b98a883b41'
assert sha(HERE/'efa-sum-formulas.json')=='9382ec822c32c5d447a709c19b94a8de19710e19d70fabc7d3b10e32f4836917'
C=lambda a,b:['C',a,b]
P=lambda a,b:['P',a,b]
Sum=lambda a,b:['BR',a,b]
E=lambda a,b:['E',a,b]
Imp=lambda a,b:['I',a,b]
a,b,c='a','b','c'
ident=P('5','9');base=P('0',ident);step=P(C('1','5'),'9')
D=lambda f:P('5',P(f,'9'))
expected=[
 E(C(C(a,b),c),C(a,C(b,c))),E(C(a,ident),a),E(C('0',a),'0'),
 E(C('5',P(a,b)),a),E(C('9',P(a,b)),b),E(P(C('5',a),C('9',a)),a),
 E(C(Sum(a,b),base),a),E(C(Sum(a,b),step),C('13',P(Sum(a,b),b))),
 E(C('13',P(ident,'0')),ident),E(C('13',P('5',C('1','9'))),C('1','13')),
 E(C('17',P(ident,'0')),ident),E(C('17',P('0',ident)),'0'),
 E(C('17',P(C('1','5'),C('1','9'))),'17'),
 E(C('21','0'),C('1','0')),E(C('21','1'),C('13',P('21','21'))),
 Imp(E(c,a),Imp(E(c,b),E(a,b))),Imp(E(a,b),E(C(a,c),C(b,c))),
 Imp(E(a,b),E(C(c,a),C(c,b))),
 Imp(E(C('5',a),C('5',b)),Imp(E(C('9',a),C('9',b)),E(a,b))),
 Imp(E(C(a,base),C(b,base)),Imp(E(C(a,step),C(c,D(a))),Imp(E(C(c,D(b)),C(b,step)),E(a,b))))]
assert json.loads((HERE/'efa-sum-formulas.json').read_text())==expected

def pair(x,y):return (x+y)*(x+y+1)//2+y
def encode(t,env,new):
    if isinstance(t,str):return int(t) if t.isdigit() else env[t]
    op,x,y=t;x,y=encode(x,env,new),encode(y,env,new)
    return {'C':4*pair(x,y),'P':4*pair(x,y)+3,'BR':4*pair(x,y)+2,
        'I':(4 if new else 2)*pair(x,y),
        'E':(4 if new else 2)*pair(x,y)+(3 if new else 1)}[op]

def recode(n):
    if n==0:return 0
    x,y=old.unpair(n//2)
    if n%2:return 4*pair(x,y)+3
    return 4*pair(recode(x),recode(y))

cases=0
for values in itertools.product(range(3),repeat=3):
    env=dict(zip(('a','b','c'),values))
    for index,formula in enumerate(expected):
        before=encode(formula,env,False);after=encode(formula,env,True)
        assert before==old.axiom(index,*values)
        assert recode(before)==after
        assert after not in (0,1,2)
        cases+=1

depths=[]
for formula in expected:
    depth=0
    while formula[0]=='I':
        assert formula[1][0]=='E';formula=formula[2];depth+=1
    assert formula[0]=='E';depths.append(depth)
target=E('0',C('1','0'));bridge=Imp(target,'1')
assert old.TARGET==encode(target,{},False)==29
assert encode(target,{},True)==recode(29)==59
assert encode(bridge,{},True)==7324

def implies(x,y):return not x or y
for h,u,d,c in itertools.product((False,True),repeat=4):
    rho=implies(implies(implies(h,u),d),implies(implies(d,h),implies(c,h)))
    assert rho

# Independent parameterization of the existing exact symbolic command API.
# This alone is not a check of the future emitted source's command effects.
sys.path.insert(0,str(HERE.parent/'q-machine'))
import check_q_pa_words as w
w.M=22
w.heads=lambda D,H,c,d,h:[w.Code('head',(j,D,H,c)) for j in range(20,0,-1)]+[w.Code('rho',(D,c,H,d)),2]
def gate(c,D,H):
    if c==D or c==H:return 0
    if all(isinstance(v,int) for v in (c,D,H)):return 7324
    return w.Code('gate',(c,D,H))
w.gate=gate
w.POP=[w.AX(0,0,0)]+[w.SHIFT]*24
w.PUSH=[w.AX(0,0,0)]+[w.SHIFT]*22+[w.MP(0)]
w.DISCARD=[w.MP(1),w.AX(1,0,0)]+[w.SHIFT]*23+[w.MP(0)]
t,st,d,h,ant,D,H,c,b=[w.var(s) for s in ('t','st','d','h','ant','D','H','c','b')]
assert w.run(w.POP,(t,w.cons(ant,st),d,h))==(t,st,0,ant)
assert w.run(w.PUSH,(t,st,d,h))==(0,w.cons(t,st),0,0)
assert w.run(w.DISCARD,(t,st,0,0))==(0,st,0,0)
word_cases=3
for j in range(1,21):
    word=w.DISCARD+[w.AX(c,D,H)]+[w.SHIFT]*(j+1)+w.pops(22-j)
    assert w.run(word,(t,st,0,0))==(w.heads(D,H,c,0,0)[j-1],st,0,0)
    word_cases+=1
assert w.run(w.DISCARD+[w.AX(1,0,0)]+w.pops(23),(t,st,0,0))==(7324,st,0,0)
word_cases+=1
for ant in (0,1,w.var('a>=2',positive=True)):
    word=[w.SHIFT,w.SHIFT,w.MP(b),w.AX(b,0,0)]+[w.SHIFT]*24
    assert w.run(word,(0,w.cons(ant,w.cons(w.I(ant,b),st)),0,0))==(None if ant==1 else (b,st,0,0))
    word_cases+=1
report={'status':'PASS_PROPOSED_RECODING_AND_ABSTRACT_WORD_REVIEW',
    'schemas':20,'exact_AST_match':True,'numeric_formula_cases':cases,
    'Horn_antecedent_counts':depths,'old_target':29,'new_target':59,'new_halt_target':1,
    'bridge':7324,'rho8_truth_cases':16,'stack_heads':22,'pop_shifts':24,
    'push_shifts':22,'discard_shifts':23,'abstract_word_cases':word_cases,
    'emitted_source_inspected':False,'runtime_or_kernel_theorem':False}
if '--source' in sys.argv:
    source=Path(sys.argv[sys.argv.index('--source')+1]).resolve()
    sys.path.insert(0,str(HERE.parent/'formula-encoding/pa196-backend'))
    import baseline as base_driver
    s,sp=base_driver.s,base_driver.sp
    inc=('CI',1)
    macros={'a':base_driver.mac['b'],'b':base_driver.mac['a'],'c':base_driver.mac['c'],
        'I':base_driver.mac['I'],'C':base_driver.mac['I'],
        'E':base_driver.mac['E'],'P':base_driver.mac['E'],
        'BR':sp.serial([base_driver.mac['I'],inc,inc])}
    def balance(items):
        if len(items)==1:return items[0]
        mid=len(items)//2;return balance(items[:mid]),balance(items[mid:])
    for value in (0,1,2,5,9,13,17,21):
        macros[str(value)]=sp.serial([base_driver.mac['Z']]+[inc]*value)
    def tokens(f):return [f] if isinstance(f,str) else tokens(f[1])+tokens(f[2])+[f[0]]
    emitted=expected+[bridge]
    word=[tok for f in emitted for tok in tokens(f)]
    emitter=balance([macros[tok] for tok in word])
    predicted=sp.apply_closed_splices(base_driver.tree,{(503,3658):emitter})
    predicted=sp.apply_closed_splices(predicted,{(50,131):macros['2']})
    actual_rows=json.loads(source.read_text());predicted_rows=s.sites(predicted)
    assert [r[1:] for r in actual_rows]==[r[1:] for r in predicted_rows]
    actual_cfg=s.graph_intervals(actual_rows)
    assert actual_cfg==s.graph_intervals(predicted_rows)==s.graph_arithmetic(actual_rows)[0]

    # Inspect the published AX macro program, rather than infer the prefix
    # from the new emitter's metadata. Its first seven operations are the
    # replaced dummy producer; its next22 remain unchanged in the CFG above.
    import re
    reference=HERE.parent/'bb196-lean-build/pa196/PA196/Source/AXProgram.lean'
    program=reference.read_text(encoding='utf-8').split('def program : List AXMacro.Op := [',1)[1].split(']',1)[0]
    prefix=re.findall(r'\.(\w+)',program)[:29]
    assert prefix[:7]==['push','copyH','push','copyD','cons','incT','incT']
    assert prefix[7:]==['readH','push','copyH','push','copyD','cons','readD',
        'push','copyD','cons','push','copyD','push','copyH','cons','push','copyA',
        'push','copyH','cons','cons','cons']
    def add(x,y):return y if x==0 else x if y==0 else ('sum',x,y)
    def cons(offset,x,y):
        return 4*pair(x,y)+offset if isinstance(x,int) and isinstance(y,int) else ('pair4',offset,x,y)
    top,stack=2,['old_top'];regs={'a':'selector','d':'old_d','h':'old_h'}
    for op in prefix[7:]:
        if op=='push':stack.append(top);top=0
        elif op.startswith('copy'):top=add(top,regs[{'copyA':'a','copyD':'d','copyH':'h'}[op]])
        elif op=='cons':top=cons(0,stack.pop(),top)
        elif op=='readH':regs['h']=add(regs['h'],'y')
        elif op=='readD':regs['d']=add(regs['d'],'x')
        else:raise AssertionError(op)
    D,H,c,u=regs['d'],regs['h'],regs['a'],'old_d'
    rho=cons(0,cons(0,cons(0,H,u),D),cons(0,cons(0,D,H),cons(0,c,H)))
    assert top==rho and stack==['old_top',2]
    env={'a':D,'b':H,'c':c};offsets={'C':0,'I':0,'P':3,'E':3,'BR':2}
    def symbolic(f):
        if isinstance(f,str):return int(f) if f.isdigit() else env[f]
        op,x,y=f;return cons(offsets[op],symbolic(x),symbolic(y))
    for tok in word:
        if tok in env:stack.append(top);top=env[tok]
        elif tok.isdigit():stack.append(top);top=int(tok)
        else:top=cons(offsets[tok],stack.pop(),top)
    assert top==7324 and stack==['old_top',2,rho]+[symbolic(f) for f in expected]
    report.update(status='PASS_ACTUAL_SOURCE_RECODING_REVIEW',emitted_source_inspected=True,
        source=str(source),source_sha256=sha(source),primitive_operations=len(actual_rows),
        exact_whole_primitive_word=True,exact_whole_CFG=True,
        independently_reconstructed_rows=21,symbolic_retained_prefix_operations=22,
        before_guard_top=7324,after_guard_top='7324 if c differs from D,H; otherwise0',
        stack='[A20,...,A1,rho8,2,old_top] ++ old_stack',
        PA_program_sha256=sha(HERE.parent/'formula-encoding/pa196-backend/upstream/PA196/Program.lean'),
        AX_program_sha256=sha(reference),source_metrics=s.metrics(sp.from_sites(actual_rows)) if hasattr(sp,'from_sites') else None)
receipt='native-pa-safe-review.json' if '--source' in sys.argv and source.name=='efa-native-pa-safe.sites.json' else 'native-pa-proposal-review.json'
(HERE/receipt).write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
