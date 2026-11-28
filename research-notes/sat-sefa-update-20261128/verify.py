"""Independent symbolic case, box-row, blank-history and congruence replay."""
from pathlib import Path
from hashlib import sha256
import json,sys,importlib.util,copy
sys.dont_write_bytecode=True
D=Path(__file__).resolve().parent;B=Path(sys.argv[1]);L=Path(sys.argv[2])
def load(p):return json.loads(p.read_text())
def digest(p):return sha256(p.read_bytes()).hexdigest()
def read(p):
    out={}
    for line in p.read_bytes().decode('ascii').splitlines():
        if line.startswith('#'):continue
        q,b,w,d,t=line.split();key=int(q),int(b);assert key not in out and d in ['L','R']
        out[key]=int(w),1 if d=='R' else -1,int(t)
    return out
win=load(D/'winner.json');n=win['states'];f=D/('sefa%d.tm'%n);assert digest(f)==win['sha256']
T=read(B/'allocation/candidate.native.tm');C=read(f);assert set(C)=={(q,b) for q in range(n) for b in (0,1)}
if '--corrupt' in sys.argv:
    w,z,t=C[0,0];C[0,0]=1-w,z,t
labels=[74]+sorted(set(q for q,b in T)-{74});m=dict(zip(labels,load(D/('map%d.json'%n)),strict=True));m[254]=n
assert m[74]==0 and set(m[q] for q in labels if m[q]>=0)==set(range(n))
seen=set()
def check(key):
    q,b=key;w,z,t=T[key];assert 0<=m[q]<n and ((0<=m[t]<n) if t!=254 else (m[t]==n))
    assert C[m[q],b]==(w,z,m[t]),('literal transition mismatch',key);seen.add(key)
for bank in [L/'formula-encoding/pa196-backend/native-box-protected-rows.json',L/'q-machine/pa-q-startup-protected-rows.json']:
    for a in load(bank)['rows']:
        key=a['q'],a['read'];assert T[key]==(a['write'],a['direction'],a['target']);check(key)
boot=load(L/'q-machine/pa-q-first-ax-bootstrap.json');q,j,h,k=74,0,0,0;tape=set();other=set()
for _ in range(boot['steps']):
    b=int(h in tape);check((q,b));w,z,q=T[q,b];v,e,j=C[j,int(k in other)]
    if w:tape.add(h)
    else:tape.discard(h)
    if v:other.add(k)
    else:other.discard(k)
    h+=z;k+=e;assert (w,z,h,m[q])==(v,e,k,j)
rows=load(B/'sefa21.sites.json');right=list(map(int,rows[50][0]))+[0]*(77-len(rows[50][0]))+[1]
for v in boot['final_frame']['physical_file']:right+=[0]+[1]*(v+1)
expect=set(boot['final_frame']['left'])|{i for i,b in enumerate(right) if b}
assert q==84 and h==-2 and other==tape and {x-k for x in other}==expect
original=load(B/'runtime64.json');checker=next(p for p in (L/'efa-runtime').glob('check_efa_candidate*.py') if digest(p)==original['checker_sha256'])
spec=importlib.util.spec_from_file_location('replay322',checker);mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
assert digest(Path(mod.rt.__file__))==original['runtime_sha256']
step=mod.rt.step
def instrument(state,br,reads):
    nextstate,moved=step(state,br,reads)
    for key in reads:check(key)
    return nextstate,moved
mod.rt.step=instrument
sys.argv=[str(checker),'--source',str(B/'sefa21.sites.json'),'--table',str(B/'allocation/candidate.native.tm'),'--skip-startup','--pad','64','--output',str(D/'runtime-replay.json')]
mod.main()
runtime=load(D/'runtime-replay.json');assert runtime['expected_cases']==runtime['cases_checked']==8804 and not runtime['failures'] and not runtime['native_box_mismatches']
mask=bytes(int((q,b) in seen) for q in labels for b in (0,1));assert mask==(D/'mask.bin').read_bytes()
report=dict(states=n,source_sha256=digest(B/'sefa21.sites.json'),sha256=digest(f),startup=boot['steps'],startup_head=k,startup_control=j,cases=runtime['cases_checked'],row_checks=len(seen),mask_sha256=sha256(mask).hexdigest(),raw_seen=len({q for q,b in seen}),image=len({m[q] for q,b in seen}),reachable_halt_rows=sum(T[key][2]==254 for key in seen))
assert report['image']==n and report['reachable_halt_rows']>0
(D/'verified.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))

