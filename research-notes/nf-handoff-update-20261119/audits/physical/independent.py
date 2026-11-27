from pathlib import Path
from collections import Counter
import sys,json,random,re,hashlib
out=Path(__file__).resolve().parent; root=out.parents[1]; old=root.parent/'nf-replication-20261119'
sys.path.insert(0,str(old));import independent_replay194 as r
n=int(sys.argv[1]);name={185:'NF_Eight_Row_185',187:'NF_Jpoint_187'}[n]
pkg=root/'packages'/(name+'_Verification')/name
r.SITES=json.loads((pkg/'source.sites.json').read_bytes());r.PC={p:i for i,(p,k,x) in enumerate(r.SITES)};r.DEPTH=max(map(len,r.PC))
r.TABLE,r.INDEX,r.START=r.read_table(pkg/'candidate.tm');r.HALT=r.INDEX['halt'];r.ENTRY=r.INDEX['d:0']
assert r.HALT==n; todo=[r.START];seen=set(todo)
for q in todo:
 for b in (0,1):
  dest=r.TABLE[2*q+b][2]
  if dest not in seen and dest!=r.HALT:seen.add(dest);todo.append(dest)
assert len(seen)==n
srcdir=pkg/('src' if n==185 else 'lean/src')
text=(srcdir/f'BootFrame{n}.lean').read_text(encoding='utf8')
snaps={}
for key in ('firstAX','safe'):
 mat=re.search(r'def '+key+r' : Layout := ⟨(-?\d+), \[([^\]]+)\], (\d+), \[([^\]]+)\], List.replicate (\d+) 0⟩',text)
 head,path,gap,regs,spares=mat.groups();path=''.join('1' if b.strip()=='true' else '0' for b in path.split(','))
 frame=(r.PC[path],r.CENTER+int(head),r.CENTER+int(head)+int(gap),[int(a)-1 for a in regs.split(',')],[0]*int(spares))
 length=int(re.search(r'theorem '+key+r'_frame : TM.run Table.machine (\d+)',text)[1])
 snaps[length]=(key,frame)
q,h,tape=r.START,r.CENTER,0
for i in range(1,max(snaps)+1):
 w,d,q=r.TABLE[2*q+((tape>>h)&1)]
 tape=(tape|1<<h) if w else tape&~(1<<h);h+=d
 assert q!=r.HALT
 if i in snaps:
  key,f=snaps[i];assert (q,h,tape)==(r.ENTRY,f[1],r.encode(f)),(key,i)
cur=snaps[max(snaps)][1];extra=0
for _ in range(300):
 ticks,cur,(q,h,tape)=r.complete(cur,(q,h,tape));extra+=ticks;assert cur is not None
rng=random.Random(805539+n);cases=Counter();steps=0
for pc,(path,k,x) in enumerate(r.SITES):
 for j in range(24):
  regs=[j]*9 if j<3 else [rng.randrange(21) for _ in range(9)]
  if j>=3 and k=='CD':regs[x]=rng.randrange(1,22) if j%2 else 0
  spare=[rng.randrange(6) for _ in range(j%15)]
  frame=(pc,r.CENTER,r.CENTER+r.DEPTH+11+j%5*4,regs,spare)
  ticks,pred,last=r.complete(frame);steps+=ticks;cases[k]+=1
  if pred is None:cases['halts']+=1
dig=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
res={'states':n,'reachable':len(seen),'transitions':len(r.TABLE),'source_rows':len(r.SITES),'full_frames':len(r.SITES)*24,'full_steps':steps,'frame_summary':cases,'blank_frames':{k:{'ticks':t,'pc':v[0],'gap':v[2]-v[1]} for t,(k,v) in snaps.items()},'post_safe_returns':300,'post_safe_steps':extra,'table_sha256':dig(pkg/'candidate.tm'),'sites_sha256':dig(pkg/'source.sites.json'),'simulator_sha256':dig(old/'independent_replay194.py')}
(out/f'independent-{n}.json').write_text(json.dumps(res,indent=2)+'\n')
print(json.dumps(res))
