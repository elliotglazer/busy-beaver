"""Bounded independent source identity/diagnostic checks; no command execution.

The universal scheduler proof is in the adjacent mathematical note. These finite
controls bind its source boundary and do not establish all-input macro execution.
"""
from pathlib import Path
import argparse, hashlib, json, math, re, time

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / 'AGENTS.md').is_file())
V = 'lanes/q-machine/viable-alternative/'
M = 'lanes/bb196-lean-build/pa196/M6/Source/'
P = 'lanes/champion-lean-build/project/Q218/Program.lean'
PINS = {
    'lanes/integration/pra-proof-translation-technique-review/ordinary-q-fixed-suppliers/native-to-q-audit/source-command-execution/source-command-execution-proof-v1.txt': '8255dbadd481c8bafc21ccc3682b5d0e5eadea59d21c871422de7c4c2a22d7e2',
    P: '1157bf1604ef8d07ce2ae3156a2afe7617b4af84e235444c79bcbe2a34b0a58b',
    V+'q-full218/source.sites.json': '70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd',
    M+'Enumeration.lean': 'ad4c8114db396437df2dce651efe76621b8ed37320abdfd14faf87609f9b41f8',
    M+'Semantics.lean': '8a3b455bd44831ce4f593dd32345dd53b17b8471bac13631b259e637faa88ce2',
    M+'CyclicDriver.lean': '0973ba4a40c60fcadf019e86db2aa9728057a96adc87a3a29a9a41d05297647a',
    M+'PhysicalRegisters.lean': '8cf8cd9d3f3798d211936a9eed13877c8f3d7d63c8d866e3d6580fd87a5ba6cf',
    V+'q218-bounded-command-word-construction.txt': '531c03138095545e2e02564af7d0d2d236b6edf211c446a3b25ac967521df990',
    V+'q218-bounded-word-execution.txt': '72152fe5112be5b6d47cbcf3bc2606978bd231d5d56ff1530ef9feb288350881',
    V+'q218-uniform-selector-correctness.txt': 'aaa053775d4a70572b18a69b510d1be14eaee1d2e0ab4344fee73bd6f8753c6f',
}

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def require(ok, label):
    if not ok: raise AssertionError(label)

def program_tree(text):
    nodes = {}
    for name, body in re.findall(r'^def (node\d+) : Tree := (.+)$', text, re.M):
        tokens = re.findall(r'node\d+|\.[a-zA-Z]+|\d+|[()]', body)
        at = 0
        def term():
            nonlocal at
            t=tokens[at]; at+=1
            if t=='(':
                r=term(); require(tokens[at]==')','balanced tree'); at+=1; return r
            if t.startswith('node'): return nodes[t]
            if t=='.node': return (term(),term())
            require(t=='.leaf','tree token')
            require(tokens[at]=='(','leaf operand'); at+=1
            op=tokens[at][1:]; at+=1
            k=None
            if op!='halt': k=int(tokens[at]); at+=1
            require(tokens[at]==')','leaf close'); at+=1
            return (op,k)
        nodes[name]=term(); require(at==len(tokens),'no ignored tree tokens')
    require(len(nodes)==176,'exact node count')
    leaves=[]
    def flatten(t,path):
        if isinstance(t[0],str):
            op={'inc':'CI','dec':'CD','continueTo':'CC','breakTo':'CB','halt':'CH'}[t[0]]
            leaves.append([path,op,t[1]])
        else:
            flatten(t[0],path+'0'); flatten(t[1],path+'1')
    flatten(nodes['node175'],'')
    return leaves

def resolver(sites):
    paths=[s[0] for s in sites]
    def locate(prefix):
        hits=[i for i,p in enumerate(paths)
              if p.startswith(prefix) or
              (prefix.startswith(p) and set(prefix[len(p):])<= {'0'})]
        require(bool(hits),'located source target'); return hits[0]
    def successor(p):
        j=p.rfind('0')
        return None if j<0 else p[:j]+'1'+'0'*(len(p)-j-1)
    def after(p):
        s=successor(p); return None if s is None else locate(s)
    def prefix_before(p,bit,k):
        ix=[j for j,b in enumerate(p) if b==bit]
        require(1<=k<=len(ix),'valid source cut'); return p[:ix[-k]]
    def resolve(i):
        p,op,k=sites[i]
        if op=='CI': return ('inc',k,after(p))
        if op=='CD': return ('dec',k,after(prefix_before(p,'0',1)),after(p))
        if op=='CC': return ('jump',locate(prefix_before(p,'1',k)))
        if op=='CB': return ('jump',after(prefix_before(p,'0',k)))
        require(op=='CH','known opcode'); return ('halt',)
    return resolve

EXPECTED = [
 ('dec',8,27,26),('jump',34),('dec',0,31,28),('inc',8,29),
 ('inc',6,30),('jump',27),('inc',0,32),('dec',6,34,33),('jump',31),
 ('dec',8,42,35),('inc',7,36),('dec',6,38,37),('jump',41),
 ('dec',7,41,39),('inc',6,40),('jump',38),('jump',34),
 ('dec',7,45,43),('inc',8,44),('jump',42),('dec',6,48,46),
 ('inc',3,47),('jump',45),('dec',3,4690,49),('dec',3,4583,50)]

def run_prefix(resolve, pc, registers, stop):
    r=list(registers); path=[]
    for _ in range(256):
        if pc==stop: return pc,r,path
        path.append(pc); ins=resolve(pc)
        if ins[0]=='halt': return 'halt',r,path
        if ins[0]=='jump': pc=ins[1]
        elif ins[0]=='inc': r[ins[1]]+=1; pc=ins[2]
        else:
            require(ins[0]=='dec','step syntax'); k=ins[1]
            if r[k]==0: pc=ins[2]
            else: r[k]-=1; pc=ins[3]
        if pc is None: pc=0
    raise AssertionError('small prefix bound exceeded')

def pair(a,b): return (a+b)*(a+b+1)//2+b
def decode(n):
    d=(math.isqrt(8*n+1)-1)//2; b=n-d*(d+1)//2
    return d-b,b
def parse(n):
    a,b=decode(n)
    if a==0: return ('SHIFT',),b
    if a==1:
        x,t=decode(b); return ('MP',x),t
    y,t=decode(b); x,t=decode(t); return ('AX',a-2,x,y),t

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--receipt',action='store_true'); args=ap.parse_args()
    start=time.monotonic()
    for path,pin in PINS.items():
        require(sha(ROOT/path)==pin,'pin '+path)
        require((ROOT/path).stat().st_size<3*1024**2,'source cap')
    sites=json.loads((ROOT/(V+'q-full218/source.sites.json')).read_text())
    generated=program_tree((ROOT/P).read_text())
    require(generated==sites and len(sites)==4702,'whole raw trie/source equality')
    res=resolver(sites)
    require([res(i) for i in range(25,50)]==EXPECTED,'exact fetch/dispatch')
    binding=(ROOT/(M+'FetchUnpairBinding.lean')).read_text()
    block=binding.split('def fetchUnpairExpected : Array Instruction := #[',1)[1].split(']',1)[0]
    translated=[]
    for line in block.splitlines():
        line=line.strip().rstrip(',')
        if not line: continue
        op=re.match(r'\.(dec|inc|jump)',line).group(1)
        nums=[int(x) for x in re.findall(r'\d+',line)]
        if op=='dec': translated.append(('dec',nums[0],nums[1]+25,nums[2]+25))
        elif op=='inc': translated.append(('inc',nums[0],nums[1]+25))
        else: translated.append(('jump',nums[0]+25))
    require(len(translated)==14 and translated==[res(i) for i in range(34,48)],'exact fetch decoder relocation')
    require(res(4689)==('jump',25) and res(4701)==('jump',0),'literal return controls')
    require(sites[50]==['1010100100000','CD',1],'startup body entry')
    require([i for i,s in enumerate(sites) if s[1]=='CH']==[10],'unique source halt')
    vs=[0,0,0,0,0,0,4,0,0]+[1]*57; perm=[6,2,0,4,3,7,8,5,1]
    logical=[vs[i] for i in perm]
    require(len(vs)==66 and logical==[4]+[0]*8,'exact physical projection')
    pc,r,path=run_prefix(res,25,[3]+[0]*8,50)
    require(pc==50 and r==logical,'candidate3 body entry')
    require(parse(3)==(('AX',0,0,0),0),'candidate3 parser')
    require(parse(0)==(('SHIFT',),0),'zero parser')
    zero_pc,_,zero_path=run_prefix(res,0,[0]*9,50)
    require(zero_pc=='halt' and zero_path==[0,4,10],'wrong-start concrete counterexample')
    controls=[]
    def reject(label, f):
        try: f()
        except AssertionError: controls.append(label); return
        raise AssertionError('negative accepted: '+label)
    reject('changed startup counter',lambda:require([0]*9==logical,'startup'))
    reject('changed startup site',lambda:require(0==50,'site'))
    reject('discarded physical spare tail',lambda:require(vs[:9]==vs,'tail'))
    reject('positive residual without predecessor',lambda:require(parse(1)==parse(0),'minus one'))
    reject('fresh candidate with predecessor',lambda:require(parse(2)==parse(3),'fresh'))
    reject('ordinary return to zero',lambda:require(res(4689)==('jump',0),'return'))
    reject('SHIFT return directly to fetch',lambda:require(res(4701)==('jump',25),'halt guard'))
    reject('candidate3 wrapper with nonempty tail',lambda:require(pair(2,pair(0,pair(0,1)))==3,'tail'))
    # These finite arithmetic controls only check the stated invariant shape.
    tri=lambda n:n*(n+1)//2
    rank_count=0
    for c in range(4,25):
        require(tri(c+1)-tri(4)<(c+1)**2,'initial rank budget')
        for N in range(4,c+2):
            for L in range(N):
                if N==c+1 and L==0: continue
                seed=N if L==0 else L-1
                N1=N+1 if L==0 else N
                _,L1=parse(seed)
                require(4<=N1<=c+1 and 0<=L1<N1,'scheduler invariant')
                require(0<=tri(c+1)-tri(N1)+L1<tri(c+1)-tri(N)+L,'rank descent')
                rank_count+=1
    additional=[V+'q218-bounded-persistent-enumeration.txt',
                'lanes/integration/pra-proof-translation-technique-review/ordinary-q-functional-compiler/runtime-frontier-audit/runtime-frontier-and-conditional-transfer.txt',
                M+'Syntax.lean', M+'FetchUnpairBinding.lean']
    inputs=dict(PINS)
    for p in additional: inputs[p]=sha(ROOT/p)
    receipt={'status':'PASS_EXACT_SOURCE_ALIGNMENT_AND_BOUNDED_CONTROLS',
             'inputs':inputs,'checker_sha256':sha(Path(__file__)),
             'source_sites':len(sites),'program_nodes':176,'initial_physical_length':66,
             'initial_logical':logical,'candidate3_to_body_prefix':path,
             'startup_AX_body_executed':False,'full_previous_candidate_execution':False,
             'negative_controls':controls,'rank_diagnostics':rank_count,
             'elapsed_seconds':time.monotonic()-start,
             'scope':'Pins, source syntax and small diagnostics only. The source note proves the universal scheduler adapter and names its exact command-execution dependency.'}
    if args.receipt: (HERE/'source-alignment-check-v2.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({k:v for k,v in receipt.items() if k not in ('inputs','candidate3_to_body_prefix')}))
    if args.receipt: print('receipt_sha256',sha(HERE/'source-alignment-check-v2.json'))

if __name__=='__main__': main()
