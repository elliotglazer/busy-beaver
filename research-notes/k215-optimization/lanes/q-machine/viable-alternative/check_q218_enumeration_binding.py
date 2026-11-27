"""Small exact-source binding and scheduler diagnostics; no AX execution."""
from pathlib import Path
import hashlib, json, math, datetime
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
source = HERE / 'q-full218/source.sites.json'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(source) == '70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
sites = json.loads(source.read_text())
def locate(s):
    for i, (q, _, _) in enumerate(sites):
        if q.startswith(s) or (s.startswith(q) and not s[len(q):].strip('0')):
            return i
    raise ValueError(s)
def after(s):
    if not s or all(x == '1' for x in s): return None
    return locate(format(int(s, 2) + 1, '0' + str(len(s)) + 'b'))
def cut(s, bit, k):
    js = [j for j, v in enumerate(s) if v == bit]
    assert 0 < k <= len(js)
    return s[:js[-k]]
def resolve(i):
    s, op, r = sites[i]
    if op == 'CI': return ('inc', r, after(s))
    if op == 'CD': return ('dec', r, after(cut(s, '0', 1)), after(s))
    if op == 'CB': return ('jump', after(cut(s, '0', r)))
    if op == 'CC': return ('jump', locate(cut(s, '1', r)))
    assert op == 'CH'
    return ('halt',)
expected = [
 ('dec',8,27,26),('jump',34),('dec',0,31,28),('inc',8,29),
 ('inc',6,30),('jump',27),('inc',0,32),('dec',6,34,33),('jump',31),
 ('dec',8,42,35),('inc',7,36),('dec',6,38,37),('jump',41),
 ('dec',7,41,39),('inc',6,40),('jump',38),('jump',34),
 ('dec',7,45,43),('inc',8,44),('jump',42),('dec',6,48,46),
 ('inc',3,47),('jump',45),('dec',3,4690,49),('dec',3,4583,50)]
assert [resolve(i) for i in range(25,50)] == expected
assert resolve(4689) == ('jump',25)
assert resolve(4701) == ('jump',0)
def pair(a,b): return (a+b)*(a+b+1)//2+b
def dec(n):
    z=(math.isqrt(8*n+1)-1)//2
    b=n-z*(z+1)//2
    return z-b,b
def parse(n):
    a,b=dec(n)
    if a==0: return (0,0,0,0),b
    if a==1:
        x,u=dec(b); return (1,x,0,0),u
    y,u=dec(b); x,u=dec(u); return (2,a-2,x,y),u
fetch_tests=[]
for n in range(6):
    for l in range(6):
        regs=[n,11,12,0,14,15,0,0,l]; start=regs[:]; pc=25; steps=0
        while pc!=48:
            ins=resolve(pc)
            if ins[0]=='inc': regs[ins[1]]+=1; pc=ins[2]
            elif ins[0]=='dec':
                r=ins[1]
                if regs[r]==0: pc=ins[2]
                else: regs[r]-=1; pc=ins[3]
            else:
                assert ins[0]=='jump'; pc=ins[1]
            steps+=1; assert steps<1000
        seed=n if l==0 else l-1
        a,b=dec(seed)
        want=[n+1 if l==0 else n,11,12,a,14,15,0,0,b]
        assert regs==want
        fetch_tests.append({'N':n,'L':l,'steps':steps,'seed':seed})
for n in range(256):
    cmd,pointer=parse(n); length=1
    assert max(cmd[1:])<=n and pointer<=n
    while pointer:
        old=pointer; _,pointer=parse(pointer-1)
        assert pointer<old
        length+=1
    assert length<=n+1
rank_tests=0
c=32; triangle=lambda n:n*(n+1)//2
for N in range(2,c+2):
    for L in range(N):
        if N==c+1 and L==0: continue
        seed=N if L==0 else L-1
        nextN=N+1 if L==0 else N
        _,nextL=parse(seed)
        old=triangle(c+1)-triangle(N)+L
        new=triangle(c+1)-triangle(nextN)+nextL
        assert 0<=nextL<nextN<=c+1 and 0<=new<old
        rank_tests+=1
report={
 'status':'PASS_SOURCE_FETCH_BINDING_AND_SMALL_DIAGNOSTICS',
 'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'source_sha256':sha(source),'script_sha256':sha(Path(__file__)),
 'fetch_ordinal_range':[25,50],'fetch_resolved':expected,
 'command_return':[4689,25],'cyclic_shift_tail':[4701,0],
 'register_roles':['N','T','W','A','D','H','X','Y','L'],
 'fetch_examples':fetch_tests,'residual_examples':256,'rank_examples':rank_tests,
 'scope':'No AX expansion, binary simulation, or general bounded-arithmetic proof follows merely from these finite tests.'}
out=HERE/'q218-enumeration-binding-diagnostics.json'
out.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:report[k] for k in ['status','source_sha256','script_sha256','residual_examples','rank_examples']}))
print('receipt_sha256',sha(out))