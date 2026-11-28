"""Splice straight-line axiom macro words into the native ZF192 address tree."""
from collections import Counter
from functools import cache
from pathlib import Path
import json, hashlib, sys
from ports import table, ports, paths, S, bind, mapped, pieces, removed, D
from frozen_formula import formula, compile_ops, check_ops

outdir=Path(__file__).resolve().parent
prefixes=pieces(mapped(bind[164][1]),mapped(bind[304][2]))
lo=mapped(bind[164][1]);hi=mapped(bind[304][2])
halt=192
I=[79,59,42,26,67,69,49,52,33,89,102]
DEC=[118,106,91,74,56,70,51,36,50,66,103]
def digest(b):return hashlib.sha256(b).hexdigest()

def build(words, method="balanced"):
    oldroot=193
    t={(oldroot if q==157 else q,b):v for (q,b),v in table.items()}
    pool={};records=[];seed=194
    for q,b in list(t):
        if (q,1) in t and q not in (157,oldroot):pool[t[q,0],t[q,1]]=q
    def state(b0,b1):
        nonlocal seed
        key=b0,b1
        if key not in pool:
            pool[key]=seed;t[seed,0],t[seed,1]=key;seed+=1
        return pool[key]
    def back(n):
        q=oldroot
        for _ in range(n):q=state((0,1,q),(1,1,q))
        return q
    def oldafter(p):
        q=oldroot
        for c in p:
            b=int(c=="0");w,dr,u=t[q,b]
            if (w,dr)!=(b,-1):return back(len(p))
            q=u
        return q
    portmap={op:vals[0] for op,vals in ports.items()}
    k=5;_,l,h=bind[k];portmap['incT']=(17,k,mapped(l),mapped(h),paths[mapped(l)],True)
    def leaf(op,p):
        q,_,l,h,old,closed=portmap[op]
        assert closed
        for i in range(l,h):
            if i not in removed:records.append((p+paths[i][len(old):],i,l,h,op))
        if op=='incT':return state((0,1,17),(1,1,17))
        return q
    @cache
    def capacity(h,z):
        if h==0 or z==3:return 1
        return capacity(h-1,z+1)+capacity(h-1,0)
    def calc(seq,p):
        if len(seq)==1:
            a=seq[0]
            if not isinstance(a,tuple):return leaf(a,p)
            l=leaf(a[0],p+'0');r=leaf(a[1],p+'1')
            return state((0,-1,r),(1,-1,l))
        z=len(p)-len(p.rstrip('0'))
        h=next(h for h in range(20) if capacity(h,z)>=len(seq))
        m=min(capacity(h-1,z+1),max(1,len(seq)//2,len(seq)-capacity(h-1,0)))
        left=calc(seq[:m],p+'0');right=calc(seq[m:],p+'1')
        return state((0,-1,right),(1,-1,left))
    original_word=words
    # Preserve the immediate parent seen at the donor PUSH and scalar-copy roots.
    stream=[];it=iter(words)
    for op in it:
        if op=='push':
            arg=next(it,None)
            if arg=='push':raise ValueError('bare zero requires lexer normalization')
            assert arg=='incT' or arg.startswith('copy')
            stream.append((op,arg))
        else:stream.append(op)
    words=stream
    roots={};counts=[]
    for k,p in enumerate(prefixes):
        chunk=words[k*len(words)//7:(k+1)*len(words)//7]
        if method=="balanced":
            counts.append(len(chunk));roots[p]=calc(chunk,p)
    if method!="balanced":
        from grammar import phrase_chunks
        trees=phrase_chunks(original_word,prefixes,int(method))
        def lay(n,p):
            if isinstance(n,str):return leaf(n,p)
            l=lay(n[0],p+'0');r=lay(n[1],p+'1')
            return state((0,-1,r),(1,-1,l))
        for p,tree in zip(prefixes,trees):roots[p]=lay(tree,p)
    def splice(p):
        if p in roots:return roots[p]
        if not any(k.startswith(p) for k in roots):return oldafter(p)
        a=splice(p+'0');b=splice(p+'1')
        return state((0,-1,b),(1,-1,a))
    new=splice("")
    t[157,0],t[157,1]=t[new,0],t[new,1]
    # Assign literal source successors before independently executing them.
    expected={}
    i=0
    while i<len(records):
        addr,_,l,h,op=records[i]
        count=sum(1 for k in range(l,h) if k not in removed)
        block=records[i:i+count]
        names={orig:p for p,orig,*_ in block}
        after=records[i+count][0] if i+count<len(records) else paths[hi]
        names[h]=after
        for p,orig,*_ in block:
            inst=S['cfg'][orig];skip=1 if inst[0]=='jump' else 2
            expected[p]=(inst[:skip],[names[j] for j in inst[skip:]])
        i+=count
    for i,(p,_) in enumerate(S["sites"]):
        if i in removed or lo<=i<hi:continue
        inst=S['cfg'][i];skip=1 if inst[0] in ('jump','halt') else 2
        assert not any(lo<j<hi for j in inst[skip:]),(i,inst)
        expected[p]=inst[:skip],[records[0][0] if j==lo else paths[j] for j in inst[skip:]]
    return t,expected

def window(p):
    assert len(p)<=38,p
    a=(1<<47)-1
    a^=(1<<39)|(1<<46)
    for j,c in enumerate(p):
        if c=='1':a^=1<<(38-j)
    return a

def replay(t,expected):
    cnt=0;used=set()
    def run(q,h,w,stop,force=False):
        for i in range(450):
            if (i or not force) and stop(q,h):return q,h,w
            if not 0<=h<47 or q==halt:raise ValueError(('outside',q,h))
            b=(w>>h)&1;used.add((q,b));v,dr,q=t[q,b]
            if b!=v:w^=1<<h
            h+=dr
        raise ValueError(('fuel',q,h))
    for p,(inst,nx) in expected.items():
        op=inst[0]
        try:
            q,h,w=run(157,38,window(p),lambda q,h:(q,h)==(157,38) if op=='jump' else q==halt if op=='halt' else h==0,True)
            cnt+=1
            if op=='jump':assert w==window(nx[0]),('jump',nx,(w^window(nx[0])).bit_length())
            if op in ('inc','dec'):
                assert q==(I if op=='inc' else DEC)[inst[1]+2],('selector',q,inst)
                returns=[(117,nx[0])] if op=='inc' else [(129,nx[0]),(117,nx[1])]
                for q,goal in returns:
                    _,_,v=run(q,1,w|1,lambda q,h:(q,h)==(157,38))
                    assert v==window(goal),('return',q,goal,(v^window(goal)).bit_length(),bin(v^window(goal)))
                    cnt+=1
        except Exception as e:raise RuntimeError((p,inst,nx,str(e))) from e
    return cnt,used

def blank(t):
    q=h=0;s=set()
    for step in range(150000):
        if (q,h,len(s))==(157,-121,186):
            left=sum(1<<(h-1-x) for x in s if x<h);right=sum(1<<(x-h) for x in s if x>=h)
            if left==0x2aaab9fffffffffffffffffffff and right==0x1f9b7bfefddffff9b27e6dede7e70fc:return step
        b=int(h in s);v,dr,q=t[q,b]
        if b!=v:
            if v:s.add(h)
            else:s.remove(h)
        h+=dr
    assert (q,h,len(s))==(157,-121,186)
    left=sum(1<<(h-1-x) for x in s if x<h);right=sum(1<<(x-h) for x in s if x>=h)
    assert left==0x2aaab9fffffffffffffffffffff and right==0x1f9b7bfefddffff9b27e6dede7e70fc
    raise AssertionError('no exact startup match')

def export(t):
    todo=[0];seen=set()
    while todo:
        q=todo.pop()
        if q in seen or q==halt:continue
        seen.add(q)
        for b in (0,1):todo.append(t[q,b][2])
    names={q:i for i,q in enumerate(sorted(seen))};names[halt]=len(seen)
    out="".join(f"{names[q]} {b} {t[q,b][0]} {'R' if t[q,b][1]==1 else 'L'} {names[t[q,b][2]]}\n" for q in sorted(seen) for b in (0,1))
    return out.encode("ascii"),len(seen)

def test(mode,mem,offset=0):
    term=formula(mode,mem,offset);word=compile_ops(term);check_ops(word,term)
    t,ex=build(word);sz=export(t)
    print(mode,mem,"states",sz[1],"macros",len(word),"instructions",len(ex),flush=True)
    n,used=replay(t,ex);boot=blank(t)
    stem=f"{mode}-{'membership' if mem else 'raw'}"
    (outdir/(stem+".tm")).write_bytes(sz[0])
    rec=dict(states=sz[1],table_sha256=digest(sz[0]),native_operations=len(word),working_sites=len(ex),verified_windows=n,boot_steps=boot,used_arms_in_windows=len(used))
    (outdir/(stem+".json")).write_text(json.dumps(rec,indent=2)+"\n")
    print(rec,flush=True)
if __name__=="__main__":test(sys.argv[1] if len(sys.argv)>1 else 'diagonal-seed',len(sys.argv)>2 and sys.argv[2]=='membership')
