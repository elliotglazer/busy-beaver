"""Deterministic source-table transplant. Synthesis only; full runtime check required."""
from pathlib import Path
from collections import defaultdict, Counter
import json,sys,functools,hashlib
ROOT=Path(__file__).resolve().parent
B=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization')
sys.dont_write_bytecode=True
sys.path.insert(0,str(B/'lanes/formula-encoding/pa196-backend'))
import baseline as pa
s=pa.s
oldrows=json.loads((ROOT/'baseline/source.sites.json').read_text(encoding='utf-8'))
newrows=json.loads((B/'lanes/efa-runtime/efa-next/efa19-identity25-direct7.sites.json').read_text(encoding='utf-8'))
old=s.tree(oldrows); new=s.tree(newrows)
T={}
for line in (ROOT/'baseline/machine.native.tm').read_text(encoding='utf-8').splitlines():
 if line.startswith('#'):continue
 q,b,w,d,t=line.split();T[int(q),int(b)]=(int(w),1 if d=='R'else -1,int(t))
groups,paths=pa.b.decoder_map(T,old)
oldstates=defaultdict(set);occ=defaultdict(list)
for q,ns in groups.items():
 for n in ns:oldstates[n].add(q)
def visit(n,p=''):
 if s.leaf(n):return
 occ[n].append(p);visit(n[0],p+'0');visit(n[1],p+'1')
visit(new)
def edge(q,p,bit):
 tape={-1:1,**{i:int(v)for i,v in enumerate(p+str(bit))}};before=dict(tape);h=len(p)
 for _ in range(100):
  if h==len(p)+1:return q if tape==before else None
  if h not in tape or(q,tape[h])not in T:return None
  w,d,q=T[q,tape[h]];tape[h]=w;h+=d
 return None
@functools.cache
def compatible(n,p,q):
 if q not in oldstates.get(n,()):return False
 for bit,ch in enumerate(n):
  if not s.leaf(ch):
   z=edge(q,p,bit)
   if z is None or not compatible(ch,p+str(bit),z):return False
 return True
fixed={n:{q for q in oldstates.get(n,())if all(compatible(n,p,q)for p in ps)} for n,ps in occ.items()}
fixed={n:qs for n,qs in fixed.items() if qs}
assert new not in fixed
leafacts=defaultdict(Counter)
for q,ns in groups.items():
 for n in ns:
  for bit,ch in enumerate(n):
   if s.leaf(ch):leafacts[ch,bit][T[q,bit]]+=1
defaults={}
for key,acts in leafacts.items():
 direct=[act for act in acts if act[:2]==(key[1],1)]
 defaults[key]=max(direct or acts,key=lambda act:(acts[act],act))
defaults[(('CC',1),1)]=(0,-1,1)
defaults[(('CC',2),1)]=(0,-1,16)
defaults[(('CB',1),1)]=(0,-1,302)
defaults[(('CI',6),1)]=(1,1,13)
mapped={n:min(qs)for n,qs in fixed.items()}
fresh=1500
for n in occ:
 if n not in mapped:
  mapped[n]=84 if n==new else fresh
  fresh+=n!=new
N=dict(T)
for n in occ:
 if n in fixed:continue
 q=mapped[n]
 for bit,ch in enumerate(n):
  if s.leaf(ch):
   if ch==('CC',3)and bit==1 and all(p=='10101'for p in occ[n]):N[q,bit]=T[18,1]
   else:N[q,bit]=defaults[ch,bit]
  else:N[q,bit]=(bit,1,mapped[ch])
reach={74};todo=[74]
for q in todo:
 for b in (0,1):
  z=N[q,b][2]
  if z!=254 and z not in reach:reach.add(z);todo.append(z)
N={k:v for k,v in N.items()if k[0]in reach}
out=ROOT/'experiments/direct7-transplant';out.mkdir(exist_ok=True)
raw=pa.b.table_bytes(N,start=74)
(out/'candidate.native.tm').write_bytes(raw)
(out/'source.sites.json').write_bytes(s.compact(newrows))
r={'status':'UNVERIFIED_SYNTHESIS','states':len(N)//2,'fresh_nodes':fresh-1500,'retained_roles':len(fixed),'source_metrics':s.metrics(new),'native_sha256':hashlib.sha256(raw).hexdigest()}
(out/'allocation.json').write_text(json.dumps(r,indent=2)+'\n',encoding='utf-8')
print(json.dumps(r))
