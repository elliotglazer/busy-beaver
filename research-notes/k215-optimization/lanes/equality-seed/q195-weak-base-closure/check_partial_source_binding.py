"""Read-only exhaustive Q195 source binding and symbolic command composition.
Writes one compact receipt in this file's owned lane. No allocation or search.
"""
from pathlib import Path
from collections import Counter
import hashlib, json, sys
ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT/'lanes/emitter-sharing'))
import source_language as src
SOURCE=ROOT/'lanes/formula-encoding/q195/q195-binary-unguarded/source.sites.json'
raw=SOURCE.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='9ce76bc3a739a7e655d5bcccf7646085fba8ad7f3049b4c13f5161afb7d67b33'
rows=json.loads(raw)
graph=src.graph_intervals(rows)
assert graph==src.graph_arithmetic(rows)[0]
assert len(graph)==2561
# Templates use local targets, including a target just after the block.
def D(r,z): return (['decrement',r],[z,None])
def I(r): return (['increment',r],[None])
def J(z): return (['identity'],[z])
def H(): return (['halt'],[])
def seq(*parts):
    out=[]
    for part in parts:
        off=len(out)
        out += [(op,[None if z is None else z+off for z in to]) for op,to in part]
    return out

def drain(a,b): return [D(a,3),I(b),J(0)]
def drain2(a,b,c): return [D(a,4),I(b),I(c),J(0)]
def clear(a): return [D(a,2),J(0)]
def copy(a): return [D(a,4),I(1),I(6),J(0),D(6,7),I(a),J(4)]
def pair():
    return [D(1,4),I(7),I(6),J(0),D(6,10),I(7),D(6,9),I(1),J(6),J(0)]
def unpair(w,h=None):
    a=[D(w,8),I(7),D(6,4),J(7),D(7,7),I(6),J(4),J(0),D(7,11),I(w),J(8)]
    return a if h is None else a+[D(6,14),I(h),J(11)]
def scale(k,out=1): return [D(7,k+2)]+[I(out)]*k+[J(0)]
def push(): return seq(drain(1,6),drain(2,1),pair(),drain(7,2))
def cons(k,off=0): return seq(unpair(2),pair(),scale(k),[I(1)]*off)
def resolved(pat,base):
    return [[op,[base+j+1 if z is None else base+z for z in tos]] for j,(op,tos) in enumerate(pat)]
def matches(at,pat):return graph[at:at+len(pat)]==resolved(pat,at)
covered=[False]*len(graph); blocks=[]
def bind(at,name,pat):
    expect=resolved(pat,at)
    assert graph[at:at+len(pat)]==expect,(at,name,next(((j,a,b) for j,(a,b) in enumerate(zip(graph[at:],expect)) if a!=b),None))
    assert not any(covered[at:at+len(pat)]),(at,name,'overlap')
    covered[at:at+len(pat)]=[True]*len(pat)
    blocks.append({'start':at,'end':at+len(pat),'kind':name})
    return at+len(pat)

# Current scheduler and sole halt. No old row numbers are used in the checker.
bind(0,'sum_one_guard',[D(5,4),D(6,3),J(0),J(5),D(6,10),D(5,7),J(5),D(6,9),J(5),J(11),H()])
bind(11,'stack_pop',unpair(2,5))
bind(25,'fetch_prefix',[D(8,2),J(9),D(0,6),I(8),I(6),J(2),I(0),D(6,9),J(6)])
bind(34,'fetch_unpair',unpair(8,3))
bind(48,'dispatch',[D(3,2549-48),D(3,2444-48)])

# Symbolic polynomial constructor form C(k,off,left,right). Distinct modes
# are intentional; term raw numbers are not recursively formula-translated.
def C(k,off,a,b):
    if isinstance(a,int) and isinstance(b,int):return k*((a+b)*(a+b+1)//2+b)+off
    return ('C',k,off,a,b)
def add(a,b):
    if a==0:return b
    if b==0:return a
    if isinstance(a,int) and isinstance(b,int):return a+b
    if isinstance(b,int) and isinstance(a,tuple) and a[0]=='C':return C(a[1],a[2]+b,a[3],a[4])
    return ('+',a,b)
Imp=lambda a,b:C(2,0,a,b)
Eq=lambda a,b:C(2,3,a,b)
B=lambda a,b:C(1,1,a,b)

at=50;top='old_t';stack=[];reg={3:'c',4:'old_d',5:'old_h'};read=[];tokens=[]
patterns=[('push',push()),('E',cons(2,3)),('B',cons(1,1)),('I',cons(2))]
patterns += [('copy'+str(r),copy(r)) for r in (3,4,5)]
patterns += [('read'+str(r),unpair(8,r)) for r in (4,5)]
patterns += [('inc',[I(1)])]
while at<2437:
    found=[(n,p) for n,p in patterns if matches(at,p)]
    assert found,('Unrecognized AX primitive block',at,graph[at])
    # Longer E includes a plain I prefix. It is an exact offset adapter.
    name,pat=max(found,key=lambda np:len(np[1]))
    tokens.append(name);at=bind(at,name,pat)
    if name=='push':stack.append(top);top=0
    elif name in ('I','E','B'):
        a=stack.pop();top={'I':Imp,'E':Eq,'B':B}[name](a,top)
    elif name=='inc':top=add(top,1)
    elif name.startswith('copy'):top=add(top,reg[int(name[4:])])
    else:
        r=int(name[4:]);val={5:'y',4:'x'}[r]
        read.append(r);reg[r]=add(reg[r],val)
assert at==2437 and read==[5,4]
a,b,c=reg[4],reg[5],reg[3]
L=Eq(B(B(a,b),c),B(a,b));A=Eq(B(a,c),a);R=Eq(c,b)
heads=[Imp(L,Imp(Imp(A,1),R)),Imp(A,L),Imp(R,L),
       Imp(Eq(c,a),Imp(Eq(c,b),Eq(a,b))),
       Imp(Eq(a,b),Eq(B(a,c),B(b,c)))]
rho=Imp(Imp(Imp(b,'old_d'),a),Imp(Imp(a,b),Imp(c,b)))
assert stack==['old_t',3,rho]+heads,('AX_stack',stack)
assert top==Imp(Eq(B(0,a),0),1),('AX_top',top)
bind(2437,'clear_selector_d_h',seq(clear(3),clear(4),clear(5)))
bind(2443,'AX_exit',[J(2548-2443)])

# The complete MP graph partitions into known macros and one comparison.
bind(2444,'MP_read',unpair(8,4))
bind(2458,'MP_save_old_t',push())
bind(2477,'MP_load_y',copy(4))
bind(2484,'MP_build_binary_implication',cons(2))
bind(2509,'MP_compare',[D(1,3),I(6),J(0),D(5,7),D(6,6),J(3),J(8),D(6,13),D(5,10),J(8),D(6,12),J(8),J(2548-2509)])
bind(2522,'MP_success_push_zero',push())
bind(2541,'MP_success_load_y',copy(4))
bind(2548,'return_fetch',[J(25-2548)])
bind(2549,'SHIFT_sum',seq(drain(1,6),drain2(5,1,6),drain(6,5)))
bind(2559,'SHIFT_guard_entry',[I(6),J(-2559)])
assert all(covered),[i for i,x in enumerate(covered) if not x]
assert [i for i,(op,_) in enumerate(graph) if op==['halt']]==[10]

# No accidental inter-block edge enters an arithmetic block's interior.
owner={i:j for j,b in enumerate(blocks) for i in range(b['start'],b['end'])}
external_entries=[]
for i,(_,tos) in enumerate(graph):
    for j in tos:
        if owner[i]!=owner[j]:
            assert j==blocks[owner[j]]['start'],('Interior macro entry',i,j)
            external_entries.append([i,j])

# Each primitive occurrence is bound, not only each distinct DAG node.
result={'status':'PASS_EXHAUSTIVE_SOURCE_BINDING_AND_SYMBOLIC_AX',
 'source_sha256':hashlib.sha256(raw).hexdigest(),'source_sites':len(rows),
 'primitive_sites_bound':sum(b['end']-b['start'] for b in blocks),
 'blocks':len(blocks),'block_kinds':dict(Counter(b['kind'] for b in blocks)),
 'external_macro_edges':len(external_entries),'no_interior_macro_entry':True,
 'unique_CH_site':10,'startup_site':50,'startup_registers':[4,0,0,0,0,0,0,0,0],
 'AX_symbolic_heads':7,'AX_final_top':'E(B(0,D),0)->1','AX_read_order':[5,4],
 'MP_constructor_multiplier':2,'all_two_resolvers_agree':True,
 'scope':'Exhaustive finite source-to-arithmetic-block identity and symbolic AX composition; mathematical partial-correctness invariants are in partial-command-invariants.txt. This is not a kernel arithmetic proof.',
 'arithmetic_blocks':blocks}
out=Path(__file__).with_name('partial-command-source-binding.json')
out.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:v for k,v in result.items() if k!='arithmetic_blocks'}))
