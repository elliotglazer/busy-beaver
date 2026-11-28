"""Source-CFG and whole-file symbolic checker for jointly rotated decoder tables."""
from pathlib import Path
from functools import lru_cache
import hashlib, json, sys
here=Path(__file__).resolve().parent
frozen=here.parent/'pra241'
check=(frozen/'check.py').read_text()
env={'__file__':str(frozen/'check.py')}
exec(compile(check.split('samples={};kinds={}',1)[0],'frozen-check.py','exec'),env)
baseline_rows=env['rows'];baseline_table=env['table'];protected=env['protected'];phys=env['physical']
def quotient(src):
 reach=[74];seen={74}
 for q in reach:
  for b in (0,1):
   t=src[q,b][2]
   if t!=254 and t not in seen:seen.add(t);reach.append(t)
 group={q:0 for q in reach};group[254]=-1
 while True:
  keys={};new={254:-1}
  for q in reach:
   sig=tuple((w,d,group[t])for b in (0,1)for w,d,t in [src[q,b]])
   if sig not in keys:keys[sig]=len(keys)
   new[q]=keys[sig]
  if new==group:break
  group=new
 records={};
 for q in reach:
  i=group[q];row=tuple((w,'R'if d==1 else'L',group[t])for b in(0,1)for w,d,t in[src[q,b]])
  if i in records:assert records[i]==row
  else:records[i]=row
 order=[group[74]];num={order[0]:0}
 for i in order:
  for w,d,t in records[i]:
   if t>=0 and t not in num:num[t]=len(order);order.append(t)
 n=len(order);num[-1]=n
 machine=''.join(f'{num[i]} {b} {w} {d} {num[t]}\n'for i in order for b,(w,d,t)in enumerate(records[i]))
 return n,machine,{q:num[group[q]]for q in group}

def source_graph(rows):
 env['rows']=rows;env['locate'].cache_clear()
 edges=[]
 pos=0
 for i,(p,o,a)in enumerate(rows):
  cuts=env['cut'];after=env['after'];loc=env['locate']
  if o=='CH':rr=[]
  elif o=='CI':rr=[after(p)]
  elif o=='CD':rr=[after(cuts(p,'0',1)),after(p)]
  elif o=='CB':rr=[after(cuts(p,'0',a))]
  else:rr=[loc(cuts(p,'1',a))]
  edges.append(rr)
 # Kraft fullness and canonical leaf order are necessary as well.
 words=[p for p,o,a in rows]
 assert words==sorted(words) and all(not b.startswith(a)for a,b in zip(words,words[1:]))
 depth=max(map(len,words));assert sum(1<<(depth-len(p))for p in words)==1<<depth
 return edges
cfg=source_graph(baseline_rows)
bootdir=here.parent/'pra243'/'native'
boot=json.loads((bootdir/'startup.json').read_bytes())
wanted={x-2 for x in boot['complete_frame']['relative_ones']}
def assess(src,edits,original,saveprefix):
 assert [z[1:]for z in src]==[z[1:]for z in baseline_rows]
 assert source_graph(src)==cfg
 assert src[50]==baseline_rows[50] and not (edits.keys()&protected.keys())
 T=original|edits;env['table']=T
 # All internal transcriptions use this projected table only.
 q,h,tape=74,0,set()
 for n in range(128704):
  w,d,q=T[q,int(h in tape)]
  if w:tape.add(h)
  else:tape.discard(h)
  h+=d
 assert q==84 and h==-2 and tape==wanted,('startup',q,h)
 dense,txt,mp=quotient(T)
 assert all(v==(dense if k==254 else v)for k,v in mp.items())
 for k,v in mp.items():
  if k!=254:assert v<dense
 stats=[0]*13;span=0;maxsteps=0;sha=hashlib.sha256();cases=0
 for i,b in sorted(env['expected']):
  p,op,arg=src[i];br=None if b==-1 else(phys[arg],b==1)
  dest=-1 if op=='CH'else cfg[i][1-b]if op=='CD'else cfg[i][0]
  extra=int(op=='CD'and b==0)
  effect=('inc',phys[arg])if op=='CI'else('dec',phys[arg])if extra else('none',)
  target=env['frame'](dest,extra,effect)if dest!=-1 else None
  state=env['frame'](i);moved=False;coeff=[0]*13
  try:
   for t in range(850):
    if moved and (state[0]==254 if target is None else state[:2]==(84,False) and env['matches'](state,target)):break
    span=max(span,env['span'](state));dc=env['coeff'](state,br)
    coeff=[a+x for a,x in zip(coeff,dc)]
    state,flag=env['step'](state,br,[]);moved|=flag
   else:raise ValueError('symbolic endpoint timeout')
   assert min(coeff)>=0 and coeff[1]>0
  except Exception as exc:raise ValueError((i,b,str(exc)[:250]))from exc
  stats=list(map(max,zip(stats,coeff)));maxsteps=max(maxsteps,t);cases+=1
  sha.update((json.dumps([i,b,dest,extra,t,coeff],separators=(',',':'))+'\n').encode())
 assert cases==5117
 receipt={'states':dense,'table_sha256':hashlib.sha256(txt.encode()).hexdigest(),
  'counts':{'source_sites':len(src),'universal_cases':cases,'startup':128704},
  'transcript_sha256':sha.hexdigest(),'max_steps':maxsteps,'coefficient_maxima':stats,'outside_span_plus10':span+10,
  'sparse_edits':[[*k,*v]for k,v in sorted(edits.items())],'native_to_dense':mp}
 assert (here/'machine.tm').read_bytes()==txt.encode() and hashlib.sha256(txt.encode()).hexdigest()=='3e358857cf608c7f997aea3cd7f4383c588f115ab2d213e4d2e142fb85513668'
 assert json.loads(json.dumps(receipt))==json.loads((here/'pra236.receipt.json').read_bytes())
 return receipt

if __name__=='__main__':
 rec=json.loads((here/'beam-236.json').read_bytes());src=json.loads((here/'beam-236.sites.json').read_bytes())
 assert hashlib.sha256((here/'beam-236.sites.json').read_bytes()).hexdigest()=='e88efba83fd675e7e62a1b135029f0b5b96764721a11322c2ebd167d7b85dea8'
 edits={(q,b):(w,d,t)for q,b,w,d,t in rec['changes']};result=assess(src,edits,baseline_table,'pra236')
 import binding
 table=baseline_table|edits;dense=binding.parse((here/'machine.tm').read_text())
 mapping=binding.check_map(236,table,dense)
 assert table[68,1]==(1,1,254) and dense[mapping[68],1]==(1,1,236)
 table[68,1]=(1,1,68);dense[mapping[68],1]=(1,1,mapping[68])
 assert mapping==binding.check_map(236,table,dense)
 env['table']=table
 state=env['frame'](10);assert src[10][1:] == ['CH',None]
 for t in range(850):
  assert state[0]!=254,'paired semantic mutation spuriously halted'
  try:state,_=env['step'](state,None,[])
  except (ValueError,KeyError,AssertionError):break
 else:assert state[0]!=254
 print(json.dumps(dict(states=result['states'],counts=result['counts'],transcript=result['transcript_sha256'],flat_max_steps=result['max_steps'],D=result['outside_span_plus10'],paired_mutation='quotient commutes; source halt leaf rejected')))
