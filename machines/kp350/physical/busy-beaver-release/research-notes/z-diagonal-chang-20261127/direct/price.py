from pathlib import Path
from functools import cache
from math import isqrt
import json, sys
from build import build,replay,blank,export,digest
from covered import live_arms,fold
from frozen_formula import formula,check_ops
out=Path(__file__).resolve().parent/"best"
def clean(t,kind="f"):
    if t in ('A','D','H'):return t
    if isinstance(t,int):return t
    op,l,r=t
    if op=='+':return (op,l,4)
    if op=='I':return (op,clean(l),clean(r))
    if op=='Q':return (op,clean(l),clean(r,'v'))
    return (op,clean(l,'v'),clean(r,'v'))

@cache
def scalar(n):
    best=('push',)+('incT',)*n
    for k in range(n//4,0,-1):
        s=(isqrt(8*k+1)-1)//2;b=k-s*(s+1)//2;a=s-b
        if not a or not b:continue
        cand=scalar(a)+scalar(b)+('cons',)+('incT',)*(n-4*k)
        if len(cand)<len(best):best=cand
    return best

def assemble(t):
    if t in ('A','D','H'):return ['push','copy'+t]
    if isinstance(t,int):return list(scalar(t))
    op,l,r=t
    if op=='+':return assemble(l)+['incT']*r
    return assemble(l)+assemble(r)+['cons']+['incT']*{'I':0,'M':1,'Q':2,'E':3}[op]

def symbolic(word,term):
    # Constant folds evaluate only closed expressions. Open expressions keep their structure.
    def imp(l,r):
        if isinstance(l,int) and isinstance(r,int) and l+r<=6:return 2*(l+r)*(l+r+1)+4*r
        return ('I',l,r)
    def plus(t,n):return t+n if isinstance(t,int) else ('+',t,n) if n else t
    def abstract(t):
        if isinstance(t,(str,int)):return t
        op,l,r=t
        if op=='+':return plus(abstract(l),r)
        return plus(imp(abstract(l),abstract(r)),{'I':0,'M':1,'Q':2,'E':3}[op])
    # For closed non-constant subexpressions, the integer can have many bits but only fixed nesting.
    stack=[];t='incoming'
    for op in word:
        if op=='push':stack.append(t);t=0
        elif op=='cons':t=imp(stack.pop(),t)
        elif op=='incT':
            if isinstance(t,tuple) and t[0]=='+':t=plus(t[1],t[2]+1)
            else:t=plus(t,1)
        else:assert t==0;t=op[-1]
    assert stack==['incoming'] and t==abstract(term)

def run(mode,tries,offset=0):
    name=mode
    term=clean(formula(mode,True));word=assemble(term);symbolic(word,term)
    out.mkdir(exist_ok=True)
    target=out/(name+'.json');best=json.loads(target.read_text())['states'] if target.exists() else 100000
    candidates=[]
    for lay in ['balanced',*range(offset,offset+tries)]:
        try:
            raw,exp=build(word,lay)
        except (ValueError,StopIteration,AssertionError) as err:continue
        data,n=export(raw)
        candidates.append((n, str(lay),lay))
    candidates.sort()
    print(name,len(word),"layout candidates",len(candidates),"best untrimmed",candidates[:3],flush=True)
    accepted=0
    for size,_,lay in candidates:
        if accepted>=4:break
        raw,exp=build(word,lay)
        try:n,arms=replay(raw,exp);boot=blank(raw)
        except (RuntimeError,AssertionError) as exc:
            print("failed layout",lay,str(exc)[:75],flush=True);continue
        mask=live_arms(raw,arms,boot);accepted+=1
        for seed in range(12):
            table,proj=fold(raw,mask,seed);q=len(table.splitlines())//2
            if q>=best:continue
            best=q
            rec=dict(states=q,sha256=digest(table),layout=lay,fold_seed=seed,untrimmed=size,program_operations=len(word),source_sites=len(exp),checked_windows=n,startup_steps=boot,covered_rows=len(mask),form="membership-only, safe label family",mode=mode)
            (out/(name+'.tm')).write_bytes(table);target.write_text(json.dumps(rec,indent=2)+'\n')
            (out/(name+'-program.json')).write_text(json.dumps(dict(ast=term,word=word),separators=(',',':'))+'\n')
            (out/(name+'-map.json')).write_text(json.dumps(dict(projection=proj,rows=sorted(mask)),separators=(',',':'))+'\n')
            print("winner",rec,flush=True)
    assert accepted,"no validated layout"

if __name__=="__main__":run(sys.argv[1],int(sys.argv[2]) if len(sys.argv)>2 else 16,int(sys.argv[3]) if len(sys.argv)>3 else 0)
