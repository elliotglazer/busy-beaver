"""Bounded exhaustive source-interface audit of Q283's frame constant.
Each variable-run check covers every natural extra gap and valid file.
It changes no table or previously accepted source/receipt.
"""
from pathlib import Path
import hashlib,json,sys,time
P=Path(__file__).parent
sys.path.insert(0,str(P.parent/'formula-encoding/pa196-backend'))
import baseline as pa
import runtime_footprint as rt

def check_gap(sites,cfg,gap,variable=True):
 checked=maxticks=maxextra=0;failures=[];coverage=set()
 for i,(path,op,arg) in enumerate(sites):
  assert len(path)<=gap
  for branch in ([True,False] if op=='CD' else [None]):
   br=(rt.physical[arg],branch) if branch is not None else None
   effect=('inc',rt.physical[arg]) if op=='CI' else ('dec',rt.physical[arg]) if op=='CD' and branch is False else ('none',)
   targets={}
   if op!='CH':
    dest=sites[cfg[i][1][0 if branch is not False else 1]][0]
    for extra in range(5):
     want=tuple(rt.BIT(int(x)) for x in dest)+(rt.RUN(0,int(variable),gap+extra-len(dest)),rt.BIT(1),rt.BOX(('plain',effect)))
     targets[rt.norm(want)]=extra
   state=(84,False,(rt.BIT(1),),tuple(rt.BIT(int(x)) for x in path)+(rt.RUN(0,int(variable),gap-len(path)),rt.BIT(1),rt.BOX(rt.NONE)))
   moved=False
   try:
    for tick in range(3000):
     if moved and op=='CH' and state[0]==254:break
     if moved and state[:2]==(84,False) and rt.normL(state[2])==rt.normL((rt.BIT(1),)) and rt.norm(state[3]) in targets:
      maxextra=max(maxextra,targets[rt.norm(state[3])]);break
     reads=[];state,m=rt.step(state,br,reads);coverage.update(reads);moved|=m
    else:raise ValueError(('fuel',i,path,op,arg))
    checked+=1;maxticks=max(maxticks,tick)
   except Exception as ex:
    failures.append({'site':i,'path':path,'depth':len(path),'op':[op,arg],
                     'branch':branch,'error':repr(ex)[:180]})
 expected=sum(2 if op=='CD' else 1 for _,op,_ in sites)
 return {'gap':gap,'variable_extra_gap':variable,'status':'PASS' if not failures else 'FAIL',
         'cases_checked':checked,'expected_cases':expected,'failure_count':len(failures),
         'failures':failures[:8],'max_symbolic_steps':maxticks,'max_extra':maxextra,
         'runtime_read_rows':sorted(coverage)}

def main():
 started=time.monotonic()
 source=P/'q-merged-native-vars.sites.json';table=P/'q283-merged-predecessor/machine.native.tm'
 raw=table.read_bytes();header,body=raw.split(b'\n',1);pa.T=pa.b.read_table(b'#! start 0\n'+body)
 sites=json.loads(source.read_text());cfg=pa.s.graph_intervals(sites)
 assert cfg==pa.s.graph_arithmetic(sites)[0]
 boxes=json.loads((pa.HERE/'native-box-protected-rows.json').read_text())
 assert all(pa.T[r['q'],r['read']]==(r['write'],r['direction'],r['target']) for r in boxes['rows'])
 minimum=max(len(path) for path,_,_ in sites)
 results=[]
 for gap in range(minimum,50):
  result=check_gap(sites,cfg,gap)
  results.append(result)
  print(json.dumps({k:v for k,v in result.items() if k not in ('runtime_read_rows','failures')}),flush=True)
 report={'status':'BOUNDED_ALL_SOURCE_GAP_AUDIT','source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
         'table_sha256':hashlib.sha256(raw).hexdigest(),'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
         'maximum_source_depth':minimum,'results':results,'seconds':time.monotonic()-started,
         'scope':'Python symbolic M6 execution. Failure is an admissibility obstruction for this unchanged symbolic contract, not necessarily a concrete machine counterexample.'}
 (P/'q283-frame-gap-audit.json').write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':main()
