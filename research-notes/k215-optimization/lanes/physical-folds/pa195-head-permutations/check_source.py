from pathlib import Path
import json, re, hashlib, datetime
HERE=Path(__file__).resolve().parent
LANES=HERE.parents[1]
SRC=LANES/'formula-encoding/pa195-head-permutations'
BASE=LANES/'formula-encoding/pa196-backend/sites196.json'
PROGRAM=LANES/'bb196-lean-build/pa196/PA196/Program.lean'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(BASE)=='7204b25d70f0bc6fbc5fbb19d0ccdcb3fa88f9d63fa3610ca0b1c950617d34f9'
N={}
for name,rhs in re.findall(r'^def (\w+) : Tree := \.node (.+)$',PROGRAM.read_text(encoding='utf-8'),re.M):
    args=re.findall(r'\(\.leaf \(\.(?:inc|dec|breakTo|continueTo) \d+\)\)|\(\.leaf \(\.halt\)\)|\b(?:node|x)\d+\b',rhs)
    assert len(args)==2
    def arg(x):
        if x in N:return N[x]
        m=re.fullmatch(r'\(\.leaf \(\.(inc|dec|breakTo|continueTo|halt)(?: (\d+))?\)\)',x)
        assert m
        return ({'inc':'CI','dec':'CD','breakTo':'CB','continueTo':'CC','halt':'CH'}[m[1]],int(m[2]) if m[2] else None)
    N[name]=tuple(map(arg,args))
def leaf(t):return isinstance(t[0],str)
def flatten(t):return [list(t)] if leaf(t) else flatten(t[0])+flatten(t[1])
def sites(t,p=''):return [[p,*t]] if leaf(t) else sites(t[0],p+'0')+sites(t[1],p+'1')
def graph(rows):
    intervals={}
    for i,(p,_,_) in enumerate(rows):
        for k in range(len(p)+1):
            q=p[:k]
            if q not in intervals:intervals[q]=[i,i+1]
            else:intervals[q][1]=i+1
    def unwind(p,edge,k):
        for j in range(len(p)-1,-1,-1):
            if p[j]==edge:
                k-=1
                if k==0:return (intervals[p[:j]][1]%len(rows)) if edge=='0' else intervals[p[:j]][0]
        return 0
    out=[]
    for i,(p,op,n) in enumerate(rows):
        after=(i+1)%len(rows)
        if op=='CI':out.append((('increment',n),(after,)))
        elif op=='CD':out.append((('decrement',n),(unwind(p,'0',1),after)))
        elif op=='CB':out.append((('identity',),(unwind(p,'0',n),)))
        elif op=='CC':out.append((('identity',),(unwind(p,'1',n),)))
        else:out.append((('halt',),()))
    return out
mac={'a':N['node58'],'b':N['node55'],'c':N['node70'],'I':N['node65']}
mac['R']=(mac['I'],('CI',1))
mac['Q']=(mac['I'],(('CI',1),('CI',1)))
mac['E']=(mac['I'],(('CI',1),(('CI',1),('CI',1))))
I=lambda a,b:('I',a,b)
R=lambda a,b:('R',a,b)
E=lambda a,b:('E',a,b)
Q=lambda a,b:('Q',a,b)
heads=[(3,1085,1381,I(R('a','b'),I(E('a','c'),R('c','b')))),
       (4,1381,1677,I(E('a','b'),I(R('c','a'),R('c','b')))),
       (6,1908,2258,I(Q('b','c'),I(Q('b',I('c','a')),Q('b','a'))))]
def tokens(f):
    if isinstance(f,str):return [f]
    a,b=f[1:]
    if f[0]=='Q':a,b=b,a
    return tokens(a)+tokens(b)+[f[0]]
def swap(f):return I(f[2][1],I(f[1],f[2][2]))
templates={k:graph(sites((t,('NEXT',None))))[:-1] for k,t in mac.items()}
orig=json.loads(BASE.read_text());og=graph(orig)
results=[]
for mask in range(8):
    path=SRC/f'exchange-mask{mask}.sites.json' if mask else BASE
    rows=json.loads(path.read_text());g=graph(rows)
    assert len(rows)==3812
    outside=inside=blocks=0
    for i,row in enumerate(rows):
        if any(mask>>j&1 and lo<=i<hi for j,(_,lo,hi,_) in enumerate(heads)):continue
        assert row[1:]==orig[i][1:] and g[i]==og[i],(mask,'outside',i)
        outside+=1
    for j,(h,lo,hi,f) in enumerate(heads):
        at=lo
        for t in tokens(swap(f) if mask>>j&1 else f):
            word=flatten(mac[t])
            for k,w in enumerate(word):
                assert rows[at+k][1:]==w,(mask,'word',at+k)
                action,dests=templates[t][k]
                assert g[at+k]==(action,tuple(d+at for d in dests)),(mask,'macro CFG',at+k)
            at+=len(word);inside+=len(word);blocks+=1
        assert at==hi
    results.append({'mask':mask,'sha256':sha(path),'rows':len(rows),'unchanged_outside':outside,
                    'verified_head_rows':inside,'verified_macro_blocks':blocks,'complete_word_and_CFG':True})
report={'status':'PASS','utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'checker_sha256':sha(Path(__file__)),'pinned_program_sha256':sha(PROGRAM),
        'method':'Independent Program parser, expected AST postfix emission, interval CFG, per-macro control templates. No author generator imports.',
        'scope':'Source word and control flow only; no literal machine runtime, proof-kernel or state-count claim.',
        'results':results}
(HERE/'source-audit-result.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':'PASS','masks':len(results),'source_rows_each':3812,'macro_blocks_each':35,'literal_runtime_checked':False}))
