"""Research runtime replay for a PA196-backed source/table. Not a kernel certificate."""
from pathlib import Path
import argparse,sys,json,hashlib,time
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'formula-encoding'/'pa196-backend'))
import baseline as pa
import runtime_footprint as rt

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def start_trace(T,limit=400000,coverage=None):
 # Exact PA196 published clean startup frame, not the first intermediate q84.
 physical_file=[0,0,0,0,0,0,2,0,0]+[1]*26
 right=[1]+[0]*47+[1]
 for v in physical_file:right += [0]+[1]*(v+1)
 target={-1}|{i for i,bit in enumerate(right)if bit}
 q=74;head=0;tape=set()
 for ticks in range(limit+1):
  if q==84 and len(tape)==len(target) and {i-head for i in tape}==target:
   return {'steps':ticks,'head':head,'relative_ones':sorted(target)}
  if ticks==limit:break
  assert(q,int(head in tape))in T,('startup halted',q,ticks)
  if coverage is not None:coverage.add((q,int(head in tape)))
  w,d,q=T[q,int(head in tape)]
  if w:tape.add(head)
  else:tape.discard(head)
  head+=d
 raise ValueError(('exact canonical startup frame not reached',q,limit))

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--source',type=Path,required=True);ap.add_argument('--table',type=Path,required=True);ap.add_argument('--output',type=Path,required=True);ap.add_argument('--limit',type=int,default=3000);a=ap.parse_args()
 started=time.monotonic();coverage=set();original=dict(pa.T);raw=a.table.read_bytes();assert raw.startswith(b'#! start 74\n')
 T=pa.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n',1))
 tree=pa.s.tree(json.loads(a.source.read_text()));sites=pa.s.sites(tree);cfg=pa.s.graph_intervals(sites)
 report={'scope':'Python translation of pinned M6.Runtime symbolic execution. Arbitrary natural gap and valid file represented symbolically; not a new Lean/Rocq certificate or proof of K/ZFC equivalence.','source':str(a.source),'source_sha256':sha(a.source),'table':str(a.table),'table_sha256':sha(a.table),'checker_sha256':sha(Path(__file__)),'runtime_sha256':sha(Path(rt.__file__)),'states':len(T)//2,'failures':[]}
 box=json.loads((pa.HERE/'native-box-protected-rows.json').read_text())
 mismatches=[(r['q'],r['read'])for r in box['rows']if T.get((r['q'],r['read']))!=(r['write'],r['direction'],r['target'])]
 report['native_box_mismatches']=mismatches
 if mismatches:report['status']='BOX_FAIL'
 else:
  try:
   base_start=start_trace(original);new_start=start_trace(T,coverage=coverage)
   assert base_start['steps']==58154,('Pinned startup mismatch',base_start)
   assert new_start['relative_ones']==base_start['relative_ones']
   report['startup_steps']=new_start['steps'];report['startup_head']=new_start['head'];report['startup_frame_matches']=True;report['startup_scope']='Exact full canonical frame from pinned PA196.Startup.Data'
  except Exception as ex:report['failures'].append({'phase':'startup','error':repr(ex)})
  pa.T=T
  checked=0;maxticks=0;maxextra=0
  for i,(path,op,arg)in enumerate(sites):
   for branch in([True,False]if op=='CD'else[None]):
    br=(rt.physical[arg],branch)if branch is not None else None
    effect=('inc',rt.physical[arg])if op=='CI'else('dec',rt.physical[arg])if op=='CD'and branch is False else('none',)
    targets={}
    if op!='CH':
     dest=sites[cfg[i][1][0 if branch is not False else 1]][0]
     for extra in range(5):
      want=tuple(rt.BIT(int(x))for x in dest)+(rt.RUN(0,1,48+extra-len(dest)),rt.BIT(1),rt.BOX(('plain',effect)))
      targets[rt.norm(want)]=extra
    state=(84,False,(rt.BIT(1),),tuple(rt.BIT(int(x))for x in path)+(rt.RUN(0,1,48-len(path)),rt.BIT(1),rt.BOX(rt.NONE)))
    assert len(path)<=48
    moved=False
    try:
     for tick in range(a.limit):
      if moved and op=='CH'and state[0]==254:break
      if moved and state[:2]==(84,False)and rt.normL(state[2])==rt.normL((rt.BIT(1),))and rt.norm(state[3])in targets:
       maxextra=max(maxextra,targets[rt.norm(state[3])]);break
      reads=[];state,m=rt.step(state,br,reads);coverage.update(reads);moved|=m
     else:raise ValueError(('fuel',i,path,op,arg))
     checked+=1;maxticks=max(maxticks,tick)
    except Exception as ex:
     report['failures'].append({'site':i,'path':path,'op':[op,arg],'branch':branch,'error':repr(ex)})
     if len(report['failures'])>=12:break
   if len(report['failures'])>=12:break
  report.update(status='PASS'if not report['failures']else'FAIL',cases_checked=checked,expected_cases=sum(2 if op=='CD'else 1 for _,op,_ in sites),max_symbolic_steps=maxticks,max_extra=maxextra)
 report['coverage']={'read_rows':sorted(coverage),'unread_rows':sorted(set(T)-coverage),'scope':'Symbolic executor and exact startup reads; abstracted box rows are additionally required.'}
 report['seconds']=time.monotonic()-started
 a.output.write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps({k:v for k,v in report.items()if k not in('scope','failures','coverage')}),flush=True)
 if report['failures']:print(json.dumps(report['failures'][:2]),flush=True)
if __name__=='__main__':main()
