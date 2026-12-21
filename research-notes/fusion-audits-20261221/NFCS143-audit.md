# Independent NF+CS 143 audit

The companion [paper](NFCS143.tex) concerns R. Gutin’s [20 December 2026 release](https://github.com/wlad-svennik/notes/tree/149f332fb84dfb1ba59ae2cac7aed308d2e6c690/nf-fiber-bb143). All paths to release material below are relative to that directory. The script below is a separate controller comparison with independently assigned instruction addresses. It does not import the release compiler or verifier.

## What is established

- Theorem 1.1 excludes all NF+CS proofs of numerical step-count upper bounds at every n ≥ 143, in EFA under ordinary Con(NF+CS).
- Theorem 8.1 gives the same conditional bound for ZFC with one Mahlo cardinal, ZFC, ZF and predicative NBG. The consistency assumption in all four conclusions is Con(NF+CS). This uses the fixed interpretation of the particular level 2 theory, a set model proof and an elementary printer for closed proof checks.
- Proposition 4.1 provides the fixed-rank NF+IP refutation used for other transfers. The names are eigenvariables, their equations are ordinary equalities, and long lists stay in the sequent context. Lemma 4.2 proves that the particular least-term formulas in the bundled interpretation also interpret IP. Theorem 7.1 gives PA ⊢ Ref(NF+CS) → H.
- No conclusion here decides the actual outcome of the machine. The arithmetic transfers are written proofs. Independently checking the finite table does not formalize these transfers in Lean.

## Boundary of the supplied Lean statements

| Declaration | Explicit hypotheses | Endpoint |
| --- | --- | --- |
| `CountingMachine.table_checked` in `proof/Numerical.lean` | None | Size 143, validity, one halt edge, graph accessibility, blank halting equivalent to `Gate42.Generated 2` |
| `Fiber.file143` in `proof/Verified143.lean` | None | Literal rendering, same machine facts, halting equivalent to first-order NF+CS refutability, nonhalting equivalent to consistency |
| `Fiber.verified143` in `proof/FiniteMahlo143.lean` | None | Adds the ZFCM equivalence and the external existential refutation and universal consistency quantifiers over levels |

The release’s own `replay.log` reports exactly `propext`, `Classical.choice`, `Quot.sound` for each of these declarations. This is an attribution to the release receipt. The present script checks the table independently and makes no Lean replay claim. None of the three displayed conclusions is the arithmetization in Theorem 1.1.

The axiom in `CantorAxioms.lean` is about any internal bijection to the singleton image. Its range and domain tests are relativized, so unused junk on a graph can be removed by restriction. The additional injection theorem needs the eight `tower` replacements listed by `reproduce.py`, in particular `TermAlgK` and `CutTermK`. In the resulting quotient, the two flags for totality and simultaneous functionality/injectivity suffice. The domain in `HinU.eval_nfaDomF` and membership in `HinU.eval_nfaMemF` describe this same quotient through `CutSysK.dm_bij`. This addresses the gap that an ambient model-existence implication by itself would leave.

## Finite checks

The complete manifest contains 187 files. The binary ZIP is hashed untouched. For the other files CRLF is converted to LF in memory only. The release reconstruction and the independent comparison agree on 143 states, 140 postfix symbols, 2,051 instructions, 3,016 records, 3,042 left exits and 431,118 startup steps. Of 27 forced-zero tests, 22 are L, three are O, and two are C. The longest interior computation takes 333 transitions.

Execute the following Python 3 block in the pinned release directory with assertions enabled. It reads the manifest, checks both published copies of the table, regenerates the word from the laws, counts the edits against `reference144.tm`, checks the local unary equations, computes the complete startup support and closes the interior comparison. The induction over arbitrary unary blocks and the interpretation of the resulting source program are in Section 3 of the paper.

```python
from pathlib import Path
from hashlib import sha256
from collections import Counter
manifest = [line.split(None,1) for line in Path('SHA256SUMS').read_text('ascii').splitlines()]
assert len(manifest)==187
for expected,name in manifest:
    raw=Path(name).read_bytes()
    if not name.endswith('.zip'):raw=raw.replace(b'\r\n',b'\n')
    assert sha256(raw).hexdigest()==expected,name
print('manifest',len(manifest))
data = Path('machine.tm').read_text('ascii')
assert sha256(data.encode()).hexdigest() == 'd8c652ec52a2a6030987d19c4077db031afb911451ddb32a8503a4edb5c4f745'
assert Path('proof/machine.tm').read_text('ascii')==data
rows=Path('word.txt').read_text('ascii').split()

def prod(x,y):return x+y+'*'
def e(x,y):return prod(x,y)+'+'
def ap(*args):
    v,*rest=args
    for w in rest:v=prod(v,w)
    return v
def H(x):return e('Z',x)
def D(x,y):return ap(H(x),y)
a,b,c,J,G='A','B','C','Z','Z+'
v=e(c,ap(c,b))
w=e(c,J)
wanted=[
    prod(ap(G,b,a,c),ap(b,H(c),ap(a,c))),
    e(prod(a,b),e(prod(a,c),prod(b,c))),
    prod(ap(J,H(c),a),c),
    e(prod(b,c),prod(ap(D(c,b),a),a)),
    prod(ap(D(ap(c,v),ap(b,v)),ap(a,b)),ap(D(c,b),ap(a,c))),
    e(prod(a,b),prod(ap(a,c),ap(b,c))),
    prod(ap(D(ap(c,ap(w,J)),ap(c,H(ap(c,b)))),ap(c,b)),ap(w,H(ap(c,b)))),
]
assert rows==wanted and sum(map(len,rows))==140
prior=Path("reference144.tm").read_text("ascii").splitlines()
assert len(prior)==288
delta=[(i//2,i%2,s,t) for i,(s,t) in enumerate(zip(prior,data.splitlines())) if s!=t]
dec=(set(range(70,112))-{75,76,92,93})|set(range(131,143))
outside=[(q,b,t.split()[2:]) for q,b,_,t in delta if q not in dec]
assert len(delta)==92 and [(q,b) for q,b,_ in outside]==[(44,0),(63,1),(66,1),(67,0),(67,1),(117,0),(120,1)]
print('changed',len(delta),len(outside))

tab=[]
for j,line in enumerate(data.splitlines()):
    q,b,x,d,t=line.split()
    assert (int(q),int(b))==divmod(j,2) and x in ('0','1') and d in ('L','R') and 0<=int(t)<=143
    tab.append((int(x),1 if d=='R' else -1,int(t)))
assert len(tab)==286 and [i for i,(_,_,t) in enumerate(tab) if t==143]==[88]
states={0}
for i in range(143): states |= {tab[2*q+b][2] for q in states if q<143 for b in (0,1)}
assert states == set(range(144))

for q in [47,*range(7,25)]: assert tab[2*q+1]==(1,-1,q)
for q in [6,25,26]: assert tab[2*q+1]==(1,1,q)
for q in range(7,25): assert tab[2*q]==(0,-1,{7:47,16:3}.get(q,q-1))
local=[
 (47,0,'0',1,2,-1,'1'),
 (2,0,'11',1,47,-1,'01'),
 (6,0,'00',2,26,2,'00'),
 (6,0,'01',3,6,1,'01'),
 (3,1,'01',3,6,2,'01'),
 (3,1,'11',7,5,2,'10'),
 (2,1,'001',2,5,3,'010'),
 (5,1,'01',5,5,2,'10'),
 (5,1,'001',4,5,3,'010'),
 (5,1,'0001',4,25,3,'0011'),
 (25,0,'01',2,25,2,'01'),
 (25,0,'001',9,25,3,'001'),
 (3,0,'001',4,25,2,'010')]
for q,j,x,n,t,k,y in local:
    cells=list(map(int,x))
    for _ in range(n):
        assert 0<=j<len(cells)
        cells[j],d,q=tab[2*q+cells[j]]
        j+=d
    assert (q,j,cells)==(t,k,list(map(int,y)))
print('local identities',len(local))

q=j=0; ink=set()
for i in range(431118):
    x,d,q=tab[2*q+(j in ink)]
    if x: ink.add(j)
    else: ink.discard(j)
    j+=d
addr=tuple(map(int,f'{(1<<40)-1-598:040b}1000101011'))
file='1'*443+'00'+''.join('1'*(v+1)+'0' for v in [0,0,9,0,30,0,49])
assert (q,j)==(127,-10)
assert ink=={i-49 for i,b in enumerate(tuple(map(int,file[::-1]))+addr+(0,0,1),-len(file)) if b}
print('boot',q,j,len(ink),min(ink),max(ink))
p=[];lbl={}
def label(s): assert s not in lbl; lbl[s]=len(p)
def U(r,a=1): p.append(('+'+r,a))
def D(r,a,b): p.append(('-'+r,a,b))
def move(r,d,z=1): D(r,1,z if type(z)==str else z+1); U(d,-1)
def dup(r,d,e): D(r,1,3); U(d); U(e,-2)
def split(r): D(r,1,6); D('L',1,2); U('O',-2); move('O','L'); U('L',-5); move('O',r)
def pair(r,k=1,z=1):
    U('T'); D('L',1,2); U('O',-2); move('T','L'); D('L',-4,1)
    if k==1: move('O',r,z)
    else: assert k==2 and r=='T' and z==1; dup('O','T','T')
def save(): move('S','L'); pair('S')
def push(r): save(); dup(r,'L','T'); move('L',r)
def star(): split('S'); pair('T',2)
label('restart'); D('S',1,4); U('O'); move('O','S','fetch')
D('T',0,1); U('T'); D('C',1,2); U('W',-2); pair('S')
label('fetch'); split('W'); move('L','R'); split('W'); move('L','B')
D('R','rank','watch'); label('rank'); D('R','saveH','mode')
label('loop'); D('R','inc','mode'); label('inc'); U('C')
label('word')
for c in ''.join(rows):
    if c=='Z': save()
    elif c=='*': star()
    elif c=='+': U('T')
    else: push(dict(A='R',B='B',C='C')[c])
end=len(p)
label('mode'); push('B'); star()
label('comp'); D('C',1,2); D('T',-1,'out')
D('B',1,3); U('T'); U('T',-2); D('T','comp','out')
label('out'); move('B','T'); D('C','rank','watch')
label('saveH'); save()
label('entry'); push('C'); star(); U('T','inc')
label('watch'); D('C',1,3); D('C',1,2); D('C',1,'halt'); D('C',0,1); split('S'); move('L','C','restart')
label('halt')
def resolve(i,r):
    if type(r)==str: return lbl[r]
    if lbl['word']<=i<end and i+r==end: return lbl['loop']
    return i+r
g=[(c,*[resolve(i,r) for r in to]) for i,(c,*to) in enumerate(p)]
print(len(p),lbl)
assert list(lbl.values())==[0,16,37,38,39,40,1953,1985,1991,1994,2004,2037,2051]
def edges(i,S):
    if i==len(g): return
    (sign,r),a,*b=g[i]
    if sign=='+': yield 25,a,S|{r}
    else:
        if r in S: yield 25,a,S
        yield 26,b[0],S-{r}
initial=frozenset('SRC')
vis={lbl['entry']:initial}; todo=list(vis)
for i in todo:
    for q,k,T in edges(i,vis[i]):
        if k not in vis or not T<=vis[k]:
            vis[k]=vis.get(k,frozenset())|T
            todo.append(k)
assert set(vis)==set(range(len(p)+1))
print('mask @fetch',vis[lbl['fetch']])
words={}; stats=Counter()
queue=[(127,39,addr,lbl['entry'],initial)]
for q,j,x,i,S in queue:
    x=list(x); n=0; stats['entries']+=1
    assert S<=vis[i]
    while True:
        while q<143 and j>=0:
            assert j<50 and n<350
            x[j],d,q=tab[2*q+x[j]]
            j+=d; n+=1
        if q==143:
            assert i==len(g)
            stats['halt']+=1
            break
        assert (8<=q<=15 or 17<=q<=24) and j==-1 and x[0]==1
        sign,k=('+',q-8) if q<=15 else ('-',q-17)
        slot='OTRBCLSW'[k]
        stats['gates']+=1
        if i==len(g) or g[i][0]!=sign+slot:
            assert sign=='-' and slot not in S and k<7
            stats['extra '+slot]+=1
            q,j=26,0
            continue
        if i in words:
            assert words[i]==tuple(x)
        else:
            words[i]=tuple(x)
            for q,k,T in edges(i,vis[i]):
                queue.append((q,0,tuple(x),k,T))
                stats[q]+=1
        break
    stats['longest']=max(stats['longest'],n)
print(len(words), stats)
assert set(words)==set(range(len(p))) and stats['halt']==1

assert stats==Counter({'gates':3042,'entries':3016,25:2051,26:964,'longest':333,'extra L':22,'extra O':3,'extra C':2,'halt':1})
assert vis[lbl['fetch']]==frozenset('OTBCLSW')
```
