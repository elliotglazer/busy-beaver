"""Finite source binding for the K214 AX producer; no Lean build or numeric sampling.
Run with python -B to avoid writing caches into read-only reference directories.
The conventional all-input proof is ax-producer-source-proof.txt.
"""
from pathlib import Path
import sys, hashlib, json, argparse
ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
# This file is in lanes/k214-lean/, so the project is three parents above the file.
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT / 'lanes/equality-seed'))
import check_source_binding as binding
sys.path.insert(0, str(ROOT / 'lanes/formula-encoding/pa196-backend'))
import baseline

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def load(rel, digest):
    return binding.read(ROOT / rel, digest)

candidate = 'lanes/formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json'
baseline_path = 'lanes/formula-encoding/pa196-backend/sites196.json'
cr, cg = load(candidate, 'cb95a219e1f4fd9fbd620fd1667312ef31975c24457adf23a01c45fa86aee8bb')
br, bg = load(baseline_path, '7204b25d70f0bc6fbc5fbb19d0ccdcb3fa88f9d63fa3610ca0b1c950617d34f9')
assert len(cr) == 4363 and len(br) == 3812
assert br == [list(row) for row in baseline.rows]
pa = 'lanes/bb196-lean-build/pa196/'
backend_program = ROOT / 'lanes/formula-encoding/pa196-backend/upstream/PA196/Program.lean'
shared_program = ROOT / (pa + 'PA196/Program.lean')
assert backend_program.read_text(encoding='utf-8') == shared_program.read_text(encoding='utf-8')

def signature(rows, graph, lo, hi):
    # Resolved semantics erases break/continue depths but retains all target PCs.
    ans = tuple((row[1] if row[1] in ('CI','CD','CH') else 'JUMP',
                 row[2] if row[1] in ('CI','CD') else None,
                 tuple(target-lo for target in graph[i]))
                for i,row in enumerate(rows[lo:hi],lo))
    assert all(0 <= target <= hi-lo for _,_,ts in ans for target in ts)
    return ans

templates = {'push':(50,69), 'copyH':(69,76), 'copyD':(95,102),
             'copyA':(389,396), 'cons':(102,129), 'incT':(129,130),
             'readH':(131,145), 'readD':(224,238)}
signatures = {key:signature(br,bg,*span) for key,span in templates.items()}
ops=[]
at=50
while at < 4209:
    matches=[]
    for key,(lo,hi) in templates.items():
        end=at+hi-lo
        if end>4209: continue
        try: actual=signature(cr,cg,at,end)
        except AssertionError: continue
        if actual==signatures[key]: matches.append((key,end))
    assert len(matches)==1,(at,matches)
    op,end=matches[0]
    ops.append((op,at,end))
    at=end
assert len(ops)==309 and at==4209

# Expressions stay symbolic. No enormous formula codes or bounded executions.
I=lambda a,b:('I',a,b)
def add(a,b):
    if a==0:return b
    if b==0:return a
    if isinstance(a,int) and isinstance(b,int):return a+b
    if isinstance(b,int) and isinstance(a,tuple) and a[0]=='add' and isinstance(a[2],int):
        return ('add',a[1],a[2]+b)
    return ('add',a,b)
M=lambda a,b:add(I(a,b),1)
Q=lambda a,b:add(I(b,a),2)
E=lambda a,b:add(I(a,b),3)
N=lambda a:I(a,1)
Ex=lambda a,p:N(Q(a,N(p)))
A='A'; D=add('d','x'); H=add('h','y'); T='T'
t=T; a=A; d='d'; h='h'; fields=['y','x']; stack=[]; snapshots={}
for op,lo,hi in ops:
    if op=='push':stack.insert(0,t);t=0
    elif op=='cons':
        assert stack,('underflow',lo)
        t=I(stack.pop(0),t)
    elif op=='copyA':t=add(t,a)
    elif op=='copyD':t=add(t,d)
    elif op=='copyH':t=add(t,h)
    elif op=='incT':t=add(t,1)
    elif op=='readH':h=add(h,fields.pop(0))
    elif op=='readD':d=add(d,fields.pop(0))
    else:raise AssertionError(op)
    if hi in [131,145,224,238,291,503,786,1085,1381,1677,1908,2258,4209]:
        snapshots[hi]=(t,list(stack),d,h,list(fields))
heads=[I(Q(D,A),I(Q(D,I(A,H)),Q(D,H))),
       Ex(H,E(H,D)), I(E(H,D),I(M(A,H),M(A,D))),
       I(M(H,D),I(E(H,A),M(A,D))),
       I(Q(D,Q(A,H)),Q(A,Q(D,H))), I(Ex(D,Q(D,H)),H),
       I(I(I(H,'d'),D),I(I(D,H),I(A,H))), Q('d','h')]
sub=lambda a,b,c:Q(c,I(M(a,c),M(b,c)))
req=lambda b,c,p:Q(b,I(Q(b,I(M(c,b),p)),p))
response=lambda a,b,c,p:Q(a,I(sub(a,b,c),req(b,c,p)))
closure=lambda a,b,c,p:Q(b,I(M(c,b),N(Q(a,I(response(a,b,c,p),p)))))
core=lambda a,b,c,p:Q(c,I(closure(a,b,c,p),N(req(b,c,p))))
eqvac=lambda a,b,c:I(E(a,b),Q(c,E(a,b)))
memvac=lambda a,b,c:I(M(a,b),Q(c,M(a,b)))
gate=lambda a,b,c:N(I(eqvac(a,b,c),I(memvac(a,b,c),core(a,b,c,c))))
assert t==gate(H,D,A) and stack==heads+[T]
assert (a,d,h,fields)==(A,D,H,[])
assert snapshots[131][:2]==(Q('d','h'),[T])
assert snapshots[291][:2]==(I(I(H,'d'),D),[Q('d','h'),T])
for pc,index in [(503,6),(786,5),(1085,4),(1381,3),(1677,2),(1908,1),(2258,0)]:
    assert snapshots[pc][:2]==(heads[index],heads[index+1:]+[T]),(pc,index)

# Guard contains two full 12-row comparisons and all frame-preserving drains.
for old in range(3658,3693):
    new=old+551
    assert br[old][1:]==cr[new][1:]
    assert [target+551 for target in bg[old]]==cg[new]
assert cg[4243]==[4350]

source_ranges = {
    'M6/Source/Semantics.lean':[[7,53]],
    'M6/Source/AXMacro.lean':[[8,43]],
    'M6/Source/AXMacroSound.lean':[[10,118]],
    'M6/Source/AXMacroPlan.lean':[[5,26]],
    'M6/Source/AXSymbolic.lean':[[8,87]],
    'M6/Source/AXPushParamSteps.lean':[[13,22]],
    'M6/Source/AXPushParam.lean':[[10,66]],
    'M6/Source/UnpairPartialSteps.lean':[[12,28]],
    'M6/Source/AXPairSteps.lean':[[13,22]],
    'M6/Source/AXPair.lean':[[10,53]],
    'M6/Source/AXTimes4.lean':[[10,18],[82,109]],
    'M6/Source/AXCons.lean':[[18,43]],
    'M6/Source/CopyToT.lean':[[8,18]],
    'M6/Source/AXGateCompareSteps.lean':[[17,32]],
    'M6/Source/AXGateCompare.lean':[[9,118]],
    'PA196/Source/Readers.lean':[[8,37],[49,84]],
    'PA196/Source/AXBindings/B000.lean':[[8,85]],
    'PA196/Source/AXBindings/B001.lean':[[24,36],[111,117]],
    'PA196/Source/AXGate.lean':[[10,114]],
    'PA196/Source/AXEffect.lean':[[10,41]],
    'PA196/Logic/Basic.lean':[[18,36]],
}
pins=[]
for rel,ranges in source_ranges.items():
    p=ROOT/(pa+rel)
    pins.append({'path':pa+rel,'sha256':sha(p),'lines':ranges})
for rel in [candidate,baseline_path,pa+'PA196/Program.lean',
            'lanes/equality-seed/check_source_binding.py',
            'lanes/formula-encoding/pa196-backend/baseline.py',
            'lanes/k214-lean/Semantic/NumericSeed.lean',
            'lanes/k214-lean/Semantic/NumericEmitter.lean',
            'lanes/k214-lean/ax-nine-shifts-source-proof.txt']:
    pins.append({'path':rel,'sha256':sha(ROOT/rel)})
result={'status':'FINITE_SOURCE_BINDING_AND_SYMBOLIC_IDENTITY_PASS',
        'scope':'Conventional primitive AX producer proof, not a Lean kernel result',
        'entry_pc':50,'macro_exit_pc':4209,'guard_exit_pc':4350,
        'macro_row_count':4159,'guard_row_count':35,'macro_count':len(ops),
        'counts':{k:sum(op==k for op,_,_ in ops) for k in templates},
        'old_program_text_matches_shared_cache_ignoring_newline_encoding':True,
        'template_spans':templates,'macro_blocks':ops,
        'all_resolved_successors_checked':True,
        'all_cons_calls_have_symbolic_stack_entry':True,
        'exact_eight_heads_plus_saved_top':True,'exact_gateCode_H_D_A':True,
        'input_fields_y_then_x_consumed':True,'guard_relocation':551,
        'snapshot_stack_lengths':{pc:len(s[1]) for pc,s in snapshots.items()},
        'inputs':pins,'checker_sha256':sha(Path(__file__))}
parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
if args.write:
    (HERE/'ax-producer-source-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:result[k] for k in ['status','macro_row_count','guard_row_count','macro_count','counts','exact_eight_heads_plus_saved_top','exact_gateCode_H_D_A']},indent=2))
