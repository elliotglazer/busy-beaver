"""Replace the EXTRA branch in the native decoder, then check all physical arms."""
from rank import *
import hashlib,json,sys
from minimize import minimize
from check_formula import check_formula
from windows import Windows,TwoBitWindows
from shared_windows import SharedWindows
from collections import defaultdict
sys.setrecursionlimit(10000)
old=packed('literal')
rows=[tuple((d&1,(d>>1)&1,d>>2) for d in [(old>>(11*(2*q+b))&2047)-1 for b in range(2)]) for q in range(451)]
rows=[[(w,dr,-1 if t==451 else t) for w,dr,t in pair] for pair in rows]
raw=list(map(list,rows))
INC=[28,81,63,47,64,78,59,77,58];DEC=[25,82,65,49,62,46,31,23,14]
issue={v:452+i for i,v in enumerate(INC)}|{v:461+i for i,v in enumerate(DEC)}|{-1:474}
ret={15:470,38:471,41:472}
controls=set()
stock=defaultdict(list)
for q in range(451):
    for p in range(2):
        for e in range(2):
            if not (graph>>(11*(8*q+4*e+2*p))&2047):continue
            t=tree((q,p,e));controls.add(q);stock[t,p,e].append(q)
slots={'i'+str(k):452+k for k in range(9)}|{k:tree(v) for k,v in OP.items()}
nop=seq(461+7,471)  # while scratch2 positive decrement. At every insertion it is zero.
old_extra=tree((155,1,0));donor=flatten(old_extra)
rankops=program()
def cover(t,start,lo,hi):
    size=len(flatten(t))
    if lo<=start and start+size<=hi:return [t]
    if start+size<=lo or start>=hi:return []
    a,b=edges[t]
    return cover(a,start,lo,hi)+cover(b,start+len(flatten(a)),lo,hi)
def abstract_ops():
    # Preserve complete donor subtrees, including their instruction association.
    if tuple(rankops[:50]) != tuple(donor[:50]):
        return [slots[o] for o in rankops]
    body=list(donor[79:730]);p=next((i for i in range(50,len(rankops)) if rankops[i:i+len(body)]==body),None)
    if p is None:
        # A regenerated donor body is checked by de Bruijn decoding below.
        return cover(old_extra,0,0,50)+[slots[o] for o in rankops[50:]]
    return cover(old_extra,0,0,50)+[slots[o] for o in rankops[50:p]]+cover(old_extra,0,79,730)+[slots[o] for o in rankops[p+len(body):]]
def admit(t,run):
    # Top-down protection of the interpreter's delimiter: address words
    # may not have eight consecutive zeroes. Protect only external closed
    # operation/sequence boundaries, where the scratch registers are zero.
    if t>=0:return t
    @functools.cache
    def lead(t):return 0 if t>=0 else 1+lead(edges[t][0])
    if run+lead(t)<=7:return t
    return seq(nop,t)
items=abstract_ops()
@functools.cache
def macros(t):
    if t in inv:return (inv[t],)
    if 452<=t<461:return ('i'+str(t-452),)
    if t>=0:return None
    a,b=map(macros,edges[t])
    return a+b if a is not None and b is not None and len(a)+len(b)<=1500 else None
def donor_parse():
    # A block can be reused at a new address when it has the same normalized
    # operation tree in the new two-bit context. Prefer blocks present in
    # more contexts before assembling the enclosing program.
    trie={};contexts=defaultdict(int)
    for t,p,e in stock:contexts[t]+=1
    for t,num in contexts.items():
        ops=macros(t)
        if not ops:continue
        node=trie
        for op in ops:node=node.setdefault(op,{})
        prior=node.get(None)
        if not prior or num>prior[0]:node[None]=(num,t)
    for op,t in slots.items():
        trie.setdefault(op,{})[None]=(4,t)
    best=[(1e8,0,0)]*(len(rankops)+1);best[-1]=(0,0,0)
    for i in reversed(range(len(rankops))):
        j=i;node=trie
        while j<len(rankops) and rankops[j] in node:
            node=node[rankops[j]];j+=1
            if None in node:
                contexts,t=node[None];cost=1+(4-contexts)/4+best[j][0]
                if cost<best[i][0]:best[i]=(cost,j,t)
    out=[];i=0
    while i<len(rankops):
        cost,j,t=best[i];assert j>i;out.append(t);i=j
    assert tuple(rankops)==sum((macros(t) for t in out),())
    return out
def shape(mode):
    if mode.startswith('layout-'):
        from layout import layout
        return layout(int(mode[7:]),donor_parse(),{t for t,p,e in stock},seq,edges,nop)
    if mode=='flat':return items
    word=donor_parse() if mode in ('cached','cached-flat') else items[:]
    if mode=='cached-flat':return word
    for _ in range(5000):
        counts=Counter(zip(word,word[1:]))
        if not counts:break
        pair,k=counts.most_common(1)[0]
        if k<2:break
        t=seq(*pair)
        # Never join so many left edges that an unbroken shared grammar
        # production violates the register delimiter on its own.
        x=t;n=0
        while x<0:n+=1;x=edges[x][0]
        if n>6:
            # Can insert a no-op ahead of the first (closed) factor.
            pairtree=seq(seq(nop,pair[0]),pair[1])
        else:pairtree=t
        new=[];i=0
        while i<len(word):
            if i+1<len(word) and (word[i],word[i+1])==pair:new.append(pairtree);i+=2
            else:new.append(word[i]);i+=1
        word=new
    return word
def balanced(word,run):
    if len(word)==1:return admit(word[0],run)
    if run>=4:return seq(nop,balanced(word,0))
    k=len(word)//2
    return seq(balanced(word[:k],run+1),balanced(word[k:],0))
def graft(original,replacement):
    counts=Counter()
    @functools.cache
    def go(t):
        if t==old_extra:counts['sites']+=1;return replacement
        if t>=0:return t
        a,b=edges[t];return seq(go(a),go(b))
    return go(original)
def audit_words(root):
    seen=set();maxlen=zero=0
    @functools.cache
    def visit(t,run,zeros,ones):
        nonlocal zero
        zero=max(zero,run)
        if t>=0:
            if 461<=t<470:assert zeros
            return 0
        a,b=edges[t];assert b not in (470,472) or (zeros if b==470 else ones)
        assert b!=473 or ones>=2
        return 1+max(visit(a,run+1,True,ones),visit(b,0,zeros,min(3,ones+1)))
    maxlen=visit(root,0,False,0)
    return maxlen,zero
@functools.cache
def realization(t,p,e):
    if (t,p,e) in stock:return stock[t,p,e][0]
    a,b=edges[t]
    def action(bit,z):
        if z<0:return bit,1,realization(z,bit,p)
        if z in (470,471,472):
            assert bit==1;return 0,0,{470:15,471:38,472:41}[z]
        if z==473:
            assert bit==1 and p;return 0,0,erase
        return bit,1,INC[z-452] if z<461 else DEC[z-461] if z<470 else -1
    return literal(action(0,a),action(1,b))
def literal(a,b):
    key=(a,b)
    if key not in newcodes:newcodes[key]=len(rows);rows.append([a,b])
    return newcodes[key]
modes=sys.argv[1:] or ['flat','grammar','cached','cached-flat'];results=[]
for mode in modes:
    rows=list(map(list,raw));newcodes={};realization.cache_clear()
    # Erase the preceding one before taking the shared depth-two restart.
    erase=literal((0,0,41),(0,0,41))
    root0=tree((7,1,0)); repl=balanced(shape(mode),0);root=graft(root0,repl)
    @functools.cache
    def body_uses(t):
        return 1 if t==old_extra else 0 if t>=0 else sum(map(body_uses,edges[t]))
    assert body_uses(root0)==1
    def closed_ops(t):
        if t==nop:return
        if t in inv:yield inv[t];return
        if t>=0:
            assert 452<=t<461;yield 'i'+str(t-452);return
        for child in edges[t]:yield from closed_ops(child)
    lowered=list(closed_ops(repl))
    fstk,formula,_=replay(lowered);bstk,baseline,_=replay(rankops)
    assert fstk[1].term==bstk[1].term and len(fstk)==len(bstk)==2 and formula.term==baseline.term
    source_check=check_formula(lowered)
    depth,zerorun=audit_words(root)
    # The slot-107 word in I0451/Bootstrap.lean must also be a valid
    # prefix in the replacement tree for the permanent-frame induction.
    ready=[1,1,1,1,0,0,0,1,0,1,1];prefix=root
    for bit in ready:
        assert prefix<0;prefix=edges[prefix][bit]
    backend=os.environ.get('RANK_BACKEND','legacy')
    use_windows=backend in ('window','shared','twobit')
    if use_windows:
        implementation={'shared':SharedWindows,'twobit':TwoBitWindows,'window':Windows}[backend](rows,edges,INC,DEC,issue,ret,literal,erase)
        base=implementation.realize(root,1,0)
    else:base=realization(root,1,0)
    # Only runtime or boot should transfer control to the global root.
    refs=[(q,b) for q,row in enumerate(rows) for b,(_,_,t) in enumerate(row) if t==7]
    assert all(q not in controls and q<451 for q,b in refs),refs
    for q,b in refs:
        w,dr,_=rows[q][b];rows[q][b]=(w,dr,base)
    # Check the physical arms against independent three-cell symbolic replay.
    # Descents into old code may take two/three steps; each such contraction
    # must reach a control whose packed-graph meaning is the desired subtree.
    visited=set();used=set()
    def verify(t,q,p,e):
        key=t,q,p,e
        if key in visited:return
        visited.add(key)
        for bit,z in enumerate(edges[t]):
            cells={-2:e,-1:p,0:bit};i=0;state=q;good=False
            for _ in range(3):
                if i not in cells or state<0:break
                used.add((state,cells[i]))
                w,dr,state=rows[state][cells[i]];cells[i]=w;i+=1 if dr else -1
                if i==1 and cells=={-2:e,-1:p,0:bit}:
                    if z>=0 and issue.get(state)==z:good=True;break
                    if z<0 and ((state in stock[z,bit,p]) if state<451 else state==realization(z,bit,p)):
                        verify(z,state,bit,p);good=True;break
                if bit and z in (470,471,472) and i==-1 and ret.get(state)==z and cells=={-2:e,-1:p,0:0}:good=True;break
                if bit and p and z==473 and i==-2 and state==41 and cells=={-2:e,-1:0,0:0}:good=True;break
            assert good,(q,bit,z,p,e)
    if use_windows:visited,used,windowStats=implementation.certify(root,base,1,0)
    else:verify(root,base,1,0)
    # The boot and interpreter have arbitrary tape on both arms. Explore
    # every control reached along either edge up to the next decoder entry.
    runtime=list({0,*INC,*DEC,*ret});done=set(runtime)
    for q in runtime:
        if q==base:continue
        for b,(_,_,t) in enumerate(rows[q]):
            used.add((q,b))
            if t>=0 and t not in done:done.add(t);runtime.append(t)
    assert depth<=94 and zerorun<=7
    def frames(table,r):
        mem=set();p=q=n=0
        while n<30_000_000:
            w,dr,q=table[q][int(p in mem)]
            if w:mem.add(p)
            else:mem.discard(p)
            p+=1 if dr else -1;n+=1
            if q==r:yield p,tuple(sorted(mem)),n
        raise AssertionError('bootstrap frame timeout')
    before,after=frames(raw,7),frames(rows,base)
    for call in range(127):
        oldpos,oldmem,oldn=next(before);newpos,newmem,newn=next(after)
        assert (newpos,newmem)==(oldpos,oldmem)
        if call==0:assert oldn==newn==39753
    # Reachability renumbering, retaining blank-tape initial state 0.
    order=[0];num={0:0}
    for q in order:
        for _,_,v in rows[q]:
            if v>=0 and v not in num:num[v]=len(order);order.append(v)
    num[-1]=len(order)
    data=''.join(f'{num[q]} {b} {w} {"R" if dr else "L"} {num[v]}\n' for q in order for b,(w,dr,v) in enumerate(rows[q])).encode()
    rec=dict(mode=mode,states=len(order),rows=2*len(order),oldStatesRetained=sum(q<451 for q in order),height=depth,longestZeroRun=zerorun,checkedControls=len(visited),ops=len(rankops),sha256=hashlib.sha256(data).hexdigest());print(rec)
    core,mapping=minimize(rows,used)
    reduced=''.join(f'{q} {b} {w} {"R" if dr else "L"} {len(core) if t<0 else t}\n' for q,pair in enumerate(core) for b,(w,dr,t) in enumerate(pair)).encode()
    f1,f2=frames(rows,base),frames(core,mapping[base])
    for call in range(127):
        assert next(f1)==next(f2)
    rec.update(unminimizedStates=rec['states'],states=len(core),rows=2*len(core),sha256=hashlib.sha256(reduced).hexdigest(),maskedRows=len(used),startupFrames=127,startupSteps=newn,formulaCheck=source_check)
    if use_windows:rec['windowContractions']=windowStats
    if backend=='shared':rec['jointlySynthesizedContextSavings']=implementation.shared
    print('verified quotient',rec)
    results.append((rec['states'],rec,reduced))
_,rec,data=min(results,key=lambda item:item[0])
suffix='-'+backend if use_windows else ''
(HERE/(presentation+suffix+'-candidate.tm')).write_bytes(data)
(HERE/('receipt.json' if presentation=='rank' and not suffix else presentation+suffix+'-receipt.json')).write_text(json.dumps(rec,indent=2)+'\n')

