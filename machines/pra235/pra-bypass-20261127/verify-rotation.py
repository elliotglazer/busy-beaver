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
combine=(here.parent/'pra243-fold'/'combine.py').read_text().split('def quotient(src):',1)[1].split("options=json.loads",1)[0]
qn={}
exec('def quotient(src):'+combine,qn)
quotient=qn['quotient']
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
 (here/(saveprefix+'.tm')).write_bytes(txt.encode())
 (here/(saveprefix+'.receipt.json')).write_text(json.dumps(receipt,indent=2))
 return receipt
if __name__=='__main__':
 runs=[]
 for x in json.loads((here/'rotations.json').read_bytes()):
  if x['changed_edges']or not x['boot_preserved']:continue
  name=x['name'];src=json.loads((here/(name+'.sites.json')).read_bytes());edits={(x['q'],b):tuple(r)for b,r in enumerate(x['edges'])}
  estimate=quotient(baseline_table|edits)[0]
  if estimate>=241:continue
  try:
   res=assess(src,edits,baseline_table,name);runs.append([name,res['states'],True]);print('PASS',name,estimate,res['table_sha256'],flush=True)
  except Exception as exc:
   runs.append([name,estimate,False,str(exc)]);print('rejected',runs[-1],flush=True)
 (here/'rotation-results.json').write_text(json.dumps(runs,indent=2))
