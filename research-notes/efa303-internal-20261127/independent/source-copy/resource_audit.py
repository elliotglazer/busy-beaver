from pathlib import Path
import json,hashlib,random
P=Path(__file__).resolve().parent
rd=lambda n:json.loads((P/'inputs'/n).read_text())
for name,item in json.loads((P/'INPUTS.json').read_text()).items():
 assert hashlib.sha256((P/name).read_bytes()).hexdigest()==item['sha256'],name
rows=rd('efa19-identity25.sites.json'); runtime=rd('runtime-source-contracts.json'); ax=rd('ax-current-source-check.json')
# Resolve source-tree targets without using the runtime receipt as oracle.
bounds={}
for i,(s,op,arg) in enumerate(rows):
 for j in range(len(s)+1):
  prefix=s[:j]
  if prefix not in bounds:bounds[prefix]=[i,i+1]
  else:bounds[prefix][1]=i+1
assert bounds['']==[0,6513]
def jump(path,bit,depth):
 while path:
  last=path[-1];path=path[:-1]
  if last==bit:
   depth-=1
   if depth==0:return bounds[path][0] if bit=='1' else bounds[path][1]
 raise AssertionError('source root escape')
g=[]
for i,(p,op,n) in enumerate(rows):
 g.append([i+1] if op=='CI' else [jump(p,'0',1),i+1] if op=='CD' else [jump(p,'0',n)] if op=='CB' else [jump(p,'1',n)] if op=='CC' else [])
for i,b,t,e,s,f,d in runtime['records']:
 assert t==(-1 if rows[i][1]=='CH' else g[i][0 if b==1 else -1])
 assert len(d)==13 and all(x>=0 for x in d) and d[1]>0
coef=[max(z[-1][i] for z in runtime['records']) for i in range(13)]
assert coef==[8,652,4,2,4,4,4,4,4,4,4,4,0]
def sig(lo,hi):
 return [(op,n if op in ['CI','CD'] else None,[x-lo for x in g[i]]) for i,(_,op,n) in enumerate(rows[lo:hi],lo)]
ref={}
for name,lo,hi in ax['macro_blocks']:
 s=sig(lo,hi)
 if name not in ref:ref[name]=(lo,hi,s)
 assert s==ref[name][2]
assert ax['macro_blocks'][0][1]==50 and ax['macro_blocks'][-1][2]==6359
assert all(x[2]==y[1] for x,y in zip(ax['macro_blocks'],ax['macro_blocks'][1:]))
# Independent small-input macro regression. The uniform polynomial proof is
# in RESOURCE-BOUND.md, not extrapolated from these tests.
def sim(lo,hi,reg,cap=2000000):
 q=lo;steps=0;peak=max(reg)
 while q!=hi:
  assert lo<=q<hi and steps<cap
  op,n=rows[q][1:]
  if op=='CI':reg[n]+=1;q=g[q][0]
  elif op=='CD':
   if reg[n]:reg[n]-=1;q=g[q][1]
   else:q=g[q][0]
  else:assert op in ['CB','CC'];q=g[q][0]
  steps+=1;peak=max(peak,max(reg))
 return steps,peak
rng=random.Random(303);cases=[]
for name,(lo,hi,_) in ref.items():
 worst=0
 for k in range(90):
  reg=[rng.randrange(13) for _ in range(9)];reg[6]=reg[7]=0
  y=max(reg);steps,peak=sim(lo,hi,reg)
  assert max(steps,peak)<=2**16*(y+1)**4
  worst=max(worst,steps)
 cases.append({'macro':name,'span':[lo,hi],'cases':90,'max_steps':worst})
# These residual blocks contain only linear drains/copies/comparisons.
small=[('fetch-prefix',25,34),('AX-guard',6359,6393),('MP-guard-prefix',6461,6464),('shift-drain',6501,6511)]
for name,lo,hi in small:
 for k in range(90):
  reg=[rng.randrange(13) for _ in range(9)];reg[6]=reg[7]=0
  y=max(reg);steps,peak=sim(lo,hi,reg)
  assert max(steps,peak)<=2**16*(y+1)**4
# Exact no-reset example through the current complete source command.
no_reset=[]
for w in [0,1]:
 reg=[4,0,w,0,0,0,0,0,0];q=25;steps=0
 while steps==0 or q!=25:
  assert steps<10000
  op,n=rows[q][1:]
  if op=='CI':reg[n]+=1;q=g[q][0]
  elif op=='CD':
   if reg[n]:reg[n]-=1;q=g[q][1]
   else:q=g[q][0]
  else:assert op in ['CB','CC'];q=g[q][0]
  steps+=1
 assert reg==[5,0,w,0,1,0,0,0,0]
 no_reset.append({'input_w':w,'output_registers':reg,'source_steps':steps})
# Complete literal blank startup, using an independently parsed dense table.
table={}
for line in (P/'inputs/machine.tm').read_text().splitlines():
 a,b,c,d,e=line.split();key=(int(a),int(b));assert key not in table
 table[key]=(int(c),1 if d=='R' else -1,int(e));assert d in ['L','R']
assert set(table)=={(q,b) for q in range(303) for b in [0,1]}
assert all(w in [0,1] and 0<=n<=303 for w,d,n in table.values())
startup=rd('startup.json');q=0;head=0;ones=set();used=set()
for step in range(startup['steps']):
 assert q<303
 b=int(head in ones);used.add((q,b));w,d,q=table[q,b]
 if w:ones.add(head)
 else:ones.discard(head)
 head+=d
assert q==75 and head==-2
assert sorted(x-head for x in ones)==startup['complete_frame']['relative_ones']
blank={'steps':startup['steps'],'control':q,'head':head,'ones':len(ones),'used_rows':len(used),'complete_tape_match':True,'receipt_coordinates':'relative to current head'}
out={'source_sha256':hashlib.sha256((P/'inputs/efa19-identity25.sites.json').read_bytes()).hexdigest(),'runtime_sha256':hashlib.sha256((P/'inputs/runtime-source-contracts.json').read_bytes()).hexdigest(),'source_rows':len(rows),'runtime_cases':len(runtime['records']),'duration_coefficient_maxima':coef,'bound_macro_count':len(ax['macro_blocks']),'macro_cases':cases,'extra_linear_cases':360,'maximum_command_blocks_used_in_paper':2048,'polynomial_macro_majorant':'2^16 (Y+1)^4','clock_inclusive_block_majorant':'Y^16 for Y>=2^16','no_reset_cases':no_reset,'literal_startup':blank,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'proof_sha256':hashlib.sha256((P/'RESOURCE-BOUND.md').read_bytes()).hexdigest(),'scope':'Exact graph/row binding and finite regression; the all-input and elementary proof is RESOURCE-BOUND.md.'}
(P/'resource-audit.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8',newline='\n')
print(json.dumps(out))
