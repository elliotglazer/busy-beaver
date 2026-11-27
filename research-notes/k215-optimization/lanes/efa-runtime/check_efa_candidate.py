"""EFA source/table symbolic replay; Python research evidence, not a kernel certificate."""
from pathlib import Path
import argparse,sys,json,hashlib,time,re
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'formula-encoding/pa196-backend'))
import baseline as pa
import runtime_footprint as rt

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def frame(pad,entry='1',spares=1):
 physical_file=[0,0,0,0,0,0,2,0,0]+[1]*spares
 assert all(x in '01' for x in entry) and len(entry)<=pad
 right=[int(x)for x in entry]+[0]*(pad-len(entry))+[1]
 for v in physical_file:right += [0]+[1]*(v+1)
 return right

def start_trace(T,start,pad,limit=100000,coverage=None,entry='1',spares=1):
 target={-1}|{i for i,b in enumerate(frame(pad,entry,spares))if b};q=start;h=0;tape=set()
 for n in range(limit+1):
  if q==84 and {i-h for i in tape}==target:return {'steps':n,'head':h,'relative_ones':sorted(target)}
  if n==limit:break
  key=(q,int(h in tape));assert key in T,('startup halted',q,n)
  if coverage is not None:coverage.add(key)
  w,d,q=T[key]
  if w:tape.add(h)
  else:tape.discard(h)
  h+=d
 raise ValueError(('exact EFA startup frame not reached',q,n))

def main():
 a=argparse.ArgumentParser();a.add_argument('--source',type=Path,required=True);a.add_argument('--table',type=Path,required=True);a.add_argument('--output',type=Path,required=True);a.add_argument('--pad',type=int,default=64);a.add_argument('--spares',type=int,default=1);a.add_argument('--entry-path',default='1');a.add_argument('--skip-startup',action='store_true');a.add_argument('--limit',type=int,default=3000);args=a.parse_args()
 begun=time.monotonic();raw=args.table.read_bytes();start=int(re.match(rb'#! start (\d+)\n',raw)[1]);T=pa.b.read_table(re.sub(rb'#! start \d+\n',b'#! start 0\n',raw,count=1));pa.T=T
 rows=json.loads(args.source.read_text());cfg=pa.s.graph_intervals(rows);coverage=set();fail=[]
 r={'scope':'Exact symbolic-segment execution of all finite source sites, with arbitrary natural gap and full register-file box. Python research replay, not a Lean/Rocq certificate or EFA consistency calibration.','source':str(args.source),'source_sha256':sha(args.source),'table':str(args.table),'table_sha256':sha(args.table),'checker_sha256':sha(Path(__file__)),'runtime_sha256':sha(Path(rt.__file__)),'states':len(T)//2,'native_start':start,'frame_padding':args.pad,'entry_path':args.entry_path,'spare_registers':args.spares}
 box=json.loads((pa.HERE/'native-box-protected-rows.json').read_text());r['native_box_mismatches']=[(x['q'],x['read'])for x in box['rows']if T.get((x['q'],x['read']))!=(x['write'],x['direction'],x['target'])]
 if r['native_box_mismatches']:fail.append({'phase':'native_box','rows':r['native_box_mismatches']})
 if args.skip_startup:r['startup_status']='OPEN'
 else:
  try:r['startup']=start_trace(T,start,args.pad,coverage=coverage,entry=args.entry_path,spares=args.spares);r['startup_status']='EXACT_FRAME_PASS'
  except Exception as ex:fail.append({'phase':'startup','error':repr(ex)});r['startup_status']='FAIL'
 checked=0;maxticks=0;maxextra=0
 for i,(path,op,arg)in enumerate(rows):
  for branch in([True,False]if op=='CD'else[None]):
   br=(rt.physical[arg],branch)if branch is not None else None
   effect=('inc',rt.physical[arg])if op=='CI'else('dec',rt.physical[arg])if op=='CD'and branch is False else('none',)
   targets={}
   if op!='CH':
    dest=rows[cfg[i][1][0 if branch is not False else 1]][0]
    for extra in range(5):
     want=tuple(rt.BIT(int(x))for x in dest)+(rt.RUN(0,1,args.pad+extra-len(dest)),rt.BIT(1),rt.BOX(('plain',effect)))
     targets[rt.norm(want)]=extra
   assert len(path)<=args.pad
   state=(84,False,(rt.BIT(1),),tuple(rt.BIT(int(x))for x in path)+(rt.RUN(0,1,args.pad-len(path)),rt.BIT(1),rt.BOX(rt.NONE)));moved=False
   try:
    for tick in range(args.limit):
     if moved and op=='CH'and state[0]==254:break
     if moved and state[:2]==(84,False)and rt.normL(state[2])==rt.normL((rt.BIT(1),))and rt.norm(state[3])in targets:
      maxextra=max(maxextra,targets[rt.norm(state[3])]);break
     reads=[];state,m=rt.step(state,br,reads);coverage.update(reads);moved|=m
    else:raise ValueError(('fuel',i,path,op,arg))
    checked+=1;maxticks=max(maxticks,tick)
   except Exception as ex:fail.append({'site':i,'path':path,'op':[op,arg],'branch':branch,'error':repr(ex)})
 r.update(status='FAIL'if fail else'RUNTIME_ONLY_PASS'if args.skip_startup else'PASS',cases_checked=checked,expected_cases=sum(2 if op=='CD'else 1 for _,op,_ in rows),max_symbolic_steps=maxticks,max_extra=maxextra,failures=fail,seconds=time.monotonic()-begun,coverage={'read_rows':sorted(coverage),'unread_rows':sorted(set(T)-coverage)})
 args.output.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items()if k not in('scope','failures','coverage','startup')})+chr(10)+json.dumps(fail[:3]),flush=True)
if __name__=='__main__':main()
