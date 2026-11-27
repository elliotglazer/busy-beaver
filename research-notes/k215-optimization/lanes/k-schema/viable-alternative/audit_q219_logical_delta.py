"""Bounded source/logic audit of Q222 -> Q221 -> Q220 -> Q219.
Reads accepted source packages. Does not allocate or replay a Turing machine.
Run with Python -B. --write saves a compact review receipt in this lane.
"""
from pathlib import Path
from functools import cache
import sys, json, hashlib, datetime, itertools
HERE=Path(__file__).resolve().parent
W=HERE.parents[2]
M=W/'lanes/q-machine/viable-alternative'
sys.path.insert(0,str(W/'lanes/q-machine/full-first-order'))
import as_baseline as base
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
I=lambda x,y:('I',x,y)
R=lambda x,y:('R',x,y)
E=lambda x,y:('E',x,y)
Q=lambda x,y:('Q',x,y)
N=lambda x:I(x,'F')
And=lambda x,y:N(I(x,N(y)))
Ex=lambda x,y:N(Q(x,N(y)))
@cache
def postfix(f):
    if isinstance(f,str):return (f,)
    op,x,y=f
    if op=='Q':x,y=y,x
    return postfix(x)+postfix(y)+(op,)
@cache
def flat(t):
    if isinstance(t[0],str):return (t,)
    return flat(t[0])+flat(t[1])
def cfg(rows):
    # Independent prefix range implementation, not the optimizer's resolver.
    spans={}
    for i,(p,op,arg) in enumerate(rows):
        for k in range(len(p)+1):
            q=p[:k]
            if q not in spans:spans[q]=[i,i+1]
            else:spans[q][1]=i+1
    def jump(p,bit,n):
        positions=[j for j,x in enumerate(p) if x==bit]
        if len(positions)<n:return 0
        q=p[:positions[-n]]
        return spans[q][1 if bit=='0' else 0]%len(rows)
    out=[]
    for i,(p,op,arg) in enumerate(rows):
        nxt=(i+1)%len(rows)
        if op=='CI':effect=['increment',arg];ds=[nxt]
        elif op=='CD':effect=['decrement',arg];ds=[jump(p,'0',1),nxt]
        elif op=='CB':effect=['identity'];ds=[jump(p,'0',arg)]
        elif op=='CC':effect=['identity'];ds=[jump(p,'1',arg)]
        else:assert op=='CH';effect=['halt'];ds=[]
        out.append([effect,ds])
    return out
sym=I(E('a','b'),E('b','a'))
eqvac=I(E('a','b'),Q('c',E('a','b')))
memvac=I(R('a','b'),Q('c',R('a','b')))
def formulas(er,reverse):
    u,v=(E('a','b'),R('a','b')) if er else (R('a','b'),E('a','b'))
    x,y,z=R(u,v),R('a',v),E(v,'b')
    left,right=I(x,I(y,z)),I(I(y,z),x)
    theory=Ex(u,Q(v,And(right,left) if reverse else And(left,right)))
    return sym,N(I(eqvac,I(memvac,N(theory))))
# Decode the six actual inherited heads, rather than relying only on names.
heads=[
    (503,786,I(Ex('b',Q('b','a')),'a')),
    (786,1085,I(Q('b',Q('c','a')),Q('c',Q('b','a')))),
    (1085,1381,I(R('a','b'),I(E('a','c'),R('c','b')))),
    (1381,1677,I(E('a','b'),I(R('c','a'),R('c','b')))),
    (1677,1908,Ex('b',E('a','b'))),
    (1908,2258,I(Q('b','c'),I(Q('b',I('c','a')),Q('b','a'))))
]
old=base.pa.rows
oldg=cfg(old)
assert oldg==base.s.graph_intervals(old)==base.s.graph_arithmetic(old)[0]
for lo,hi,f in heads:
    parsed,_=base.pa.parse(base.pa.tree,lo,hi)
    assert parsed==[(f,lo,hi)]
    assert tuple((op,arg) for _,op,arg in old[lo:hi])==sum((flat(base.mac[t]) for t in postfix(f)),())
records={};data={};graph={}
variants=[(222,'cadj-computed-binders.sites.json',False,False),
          (221,'cadj-row-binders-ER.sites.json',True,False),
          (220,'q221-width3.sites.json',True,False),
          (219,'cadj-ER-conjunct-only.sites.json',True,True)]
for n,alias,er,reverse in variants:
    package=M/f'q-full{n}';source=package/'source.sites.json'
    artifact=json.loads((package/'artifact.json').read_text())
    assert source.read_bytes()==(M/alias).read_bytes()
    assert sha(source)==artifact['source_sha256']
    rows=json.loads(source.read_text());tree=base.s.tree(rows)
    g=cfg(rows)
    assert g==base.s.graph_intervals(rows)==base.s.graph_arithmetic(rows)[0]
    fs=formulas(er,reverse);tokens=sum((postfix(f) for f in fs),())
    expected=sum((flat(base.mac[t]) for t in tokens),())
    lo,hi=2258,len(rows)-154
    assert tuple((op,arg) for _,op,arg in rows[lo:hi])==expected
    parsed,_=base.pa.parse(tree,lo,hi)
    assert tuple(f for f,a,z in parsed)==fs
    assert parsed[0][1]==lo and parsed[0][2]==parsed[1][1] and parsed[1][2]==hi
    # Canonical closed-macro concatenation certifies every optimized control edge.
    emitted=base.sp.serial([base.mac[t] for t in tokens])
    canonical=base.sp.apply_closed_splices(base.pa.tree,{(2258,3658):emitted})
    assert flat(tree)==flat(canonical)
    assert g==cfg(base.s.sites(canonical))
    delta=len(rows)-len(old)
    def remap(j):
        if j<2258:return j
        if j>=3658:return j+delta
        assert j==2258,('outside jump enters deleted emitter interior',j)
        return j
    count=0
    for j in list(range(2258))+list(range(3658,len(old))):
        k=remap(j)
        assert rows[k][1:]==old[j][1:]
        assert g[k]==[oldg[j][0],[remap(t) for t in oldg[j][1]]]
        count+=1
    assert count==2412
    for a,z,f in heads:
        assert base.pa.parse(tree,a,z)[0]==[(f,a,z)]
    data[n]=rows;graph[n]=g
    records[n]={
        'source_sha256':sha(source),'artifact_sha256':sha(package/'artifact.json'),
        'alias':alias,'leaves':len(rows),'emitter_interval':[lo,hi],
        'symmetry_interval':[parsed[0][1],parsed[0][2]],
        'guarded_bundle_interval':[parsed[1][1],parsed[1][2]],
        'outside_instructions_and_control_edges_checked':count,
        'expected_forms':fs,'postfix_tokens':len(tokens),
        'parsed_exact_expected_forms':True,'canonical_word_and_cfg_equal':True,
        'metrics':base.s.metrics(tree)}
assert [r[1:] for r in data[221]]==[r[1:] for r in data[220]]
assert graph[221]==graph[220]
assert data[221]!=data[220]
# Finite truth table verifies the exact selected formula, with false fixed.
truth=[]
for x,y,z in itertools.product([False,True],repeat=3):
    imp=lambda a,b:(not a)or b
    conjunction=lambda a,b:not imp(a,not b)
    a,b=imp(x,imp(y,z)),imp(imp(y,z),x)
    before,after=conjunction(a,b),conjunction(b,a)
    assert before==after==(x==imp(y,z))
    truth.append({'X':x,'Y':y,'Z':z,'old':before,'new':after})
# Shape-level alpha check: map the two fresh labels in binding/atom positions,
# leaving the distinguished F atom and all surrounding guard formulas fixed.
def swap_labels(f,u,v):
    if isinstance(f,str):return f
    op,a,b=f
    def label(t):return v if t==u else u if t==v else t
    if op in ('R','E'):return op,label(a),label(b)
    if op=='Q':return op,label(a),swap_labels(b,u,v)
    return op,swap_labels(a,u,v),swap_labels(b,u,v)
u,v=R('a','b'),E('a','b')
assert tuple(swap_labels(f,u,v)for f in formulas(False,False))==formulas(True,False)
pins=[Path(__file__),Path(base.__file__),Path(base.pa.__file__),Path(base.s.__file__),Path(base.sp.__file__),
      W/'lanes/formula-encoding/pa196-backend/upstream/PA196/Program.lean',
      HERE/'complement-adjunction-interpretation.txt',HERE/'symmetry-head-adapter.txt',
      W/'lanes/logical-basis/bb195-metatheory/complement-adjunction-review.txt']
for name in ['price_cadj.py','price_cadj_binders.py','price_q221_width.py','price_cadj_final_matrices.py']:
    pins.append(M/name)
result={
    'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status':'PASS_SOURCE_AND_CONVENTIONAL_LOGICAL_DELTA',
    'scope':'Four literal sources checked; no binary table/runtime check or kernel/internal arithmetic theorem is claimed.',
    'packages':records,
    'inherited_head_spans_and_formulas':heads,
    'Q221_Q220_identical_primitive_word_and_CFG':True,
    'fresh_binder_alpha_shape_exact':True,
    'freshness_proof':'p=pair(a,b)>=a,b; 4p+1 and 4p+3 exceed a,b and zero and differ modulo four. Alpha transport is capture-free, with F fixed.',
    'truth_table':truth,
    'pins':[{'path':str(p.relative_to(W)),'sha256':sha(p)}for p in pins]}
if '--write'in sys.argv:
    (HERE/'q219-logical-delta-audit.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps({'status':result['status'],'packages':{n:{k:v[k]for k in ['source_sha256','leaves','emitter_interval','symmetry_interval','guarded_bundle_interval']}for n,v in records.items()},'heads':len(heads),'outside_each':2412,'Q221_Q220_word_CFG_equal':True,'truth_cases':len(truth)}))
