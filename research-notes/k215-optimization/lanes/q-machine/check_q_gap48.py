"""Full symbolic runtime and literal blank-start checks for Q candidates.
Uses the pinned PA196-backed M6 symbolic executor; not a kernel proof.
"""
from pathlib import Path
import argparse,hashlib,json,sys,time
P=Path(__file__).parent
sys.path.insert(0,str(P.parent/'formula-encoding/pa196-backend'))
import baseline as pa
import runtime_footprint as rt
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()

def startup(table,start,gap):
 physical=[0,0,0,0,0,0,2,0,0,1];bits=[]
 for value in physical:bits += [0]+[1]*(value+1)
 expected={-1,gap}|{gap+1+i for i,bit in enumerate(bits) if bit}
 q=start;head=0;tape=set();reads=set()
 for steps in range(20000):
  if q==84:
   assert head==0 and tape==expected,('Wrong startup frame',head,sorted(tape))
   return {'steps':steps,'head':head,'gap':gap,'physical_file':physical,'one_cells':sorted(tape),'read_rows':sorted(reads)}
  bit=int(head in tape);reads.add((q,bit));w,d,q=table[q,bit]
  if w:tape.add(head)
  else:tape.discard(head)
  head+=d
 raise AssertionError('Startup exceeded bound')

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--source',type=Path,required=True)
 ap.add_argument('--table',type=Path,required=True);ap.add_argument('--output',type=Path,required=True)
 a=ap.parse_args();started=time.monotonic();raw=a.table.read_bytes();header,body=raw.split(b'\n',1)
 assert header.startswith(b'#! start ');start=int(header[9:])
 table=pa.b.read_table(b'#! start 0\n'+body);pa.T=table
 sites=json.loads(a.source.read_text());tree=pa.s.tree(sites)
 cfg=pa.s.graph_intervals(sites);assert cfg==pa.s.graph_arithmetic(sites)[0]
 report={'scope':'Complete source-site symbolic M6 runtime plus exact full-tape blank startup; Python checker, not a kernel theorem.',
         'source_sha256':sha(a.source),'table_sha256':sha(a.table),'checker_sha256':sha(Path(__file__)),
         'runtime_sha256':sha(Path(rt.__file__)),'states':len(table)//2,'failures':[]}
 box=json.loads((pa.HERE/'native-box-protected-rows.json').read_text())
 mismatches=[(r['q'],r['read']) for r in box['rows'] if table.get((r['q'],r['read']))!=(r['write'],r['direction'],r['target'])]
 report['native_box_mismatches']=mismatches
 assert not mismatches,mismatches
 report['startup']=startup(table,start,48)
 # Check the dense deliverable is exactly the same table under its state map.
 labels=[start]+sorted({q for q,bit in table}-{start});dense={q:i for i,q in enumerate(labels)};dense[254]=len(labels)
 binary=''.join(f'{dense[q]} {bit} {w} {"R" if d==1 else "L"} {dense[n]}\n' for q in labels for bit in (0,1) for w,d,n in [table[q,bit]]).encode()
 assert binary==(a.table.parent/'machine.tm').read_bytes()
 report['dense_sha256']=hashlib.sha256(binary).hexdigest()
 coverage=set();checked=maxticks=maxextra=0
 for i,(path,op,arg) in enumerate(sites):
  assert len(path)<=38
  for branch in ([True,False] if op=='CD' else [None]):
   br=(rt.physical[arg],branch) if branch is not None else None
   effect=('inc',rt.physical[arg]) if op=='CI' else ('dec',rt.physical[arg]) if op=='CD' and branch is False else ('none',)
   targets={}
   if op!='CH':
    dest=sites[cfg[i][1][0 if branch is not False else 1]][0]
    for extra in range(5):
     want=tuple(rt.BIT(int(x)) for x in dest)+(rt.RUN(0,1,48+extra-len(dest)),rt.BIT(1),rt.BOX(('plain',effect)))
     targets[rt.norm(want)]=extra
   state=(84,False,(rt.BIT(1),),tuple(rt.BIT(int(x)) for x in path)+(rt.RUN(0,1,48-len(path)),rt.BIT(1),rt.BOX(rt.NONE)))
   moved=False
   try:
    for tick in range(3000):
     if moved and op=='CH' and state[0]==254:break
     if moved and state[:2]==(84,False) and rt.normL(state[2])==rt.normL((rt.BIT(1),)) and rt.norm(state[3]) in targets:
      maxextra=max(maxextra,targets[rt.norm(state[3])]);break
     reads=[];state,m=rt.step(state,br,reads);coverage.update(reads);moved|=m
    else:raise ValueError(('fuel',i,path,op,arg))
    checked+=1;maxticks=max(maxticks,tick)
   except Exception as ex:report['failures'].append({'site':i,'path':path,'op':[op,arg],'branch':branch,'error':repr(ex)})
 report.update(status='PASS' if not report['failures'] else 'FAIL',cases_checked=checked,
               expected_cases=sum(2 if op=='CD' else 1 for _,op,_ in sites),max_symbolic_steps=maxticks,
               max_extra=maxextra,frame_gap_constant=48,coverage={'read_rows':sorted(coverage)},seconds=time.monotonic()-started)
 a.output.write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps({k:v for k,v in report.items() if k not in ('coverage','startup','scope')}))

if __name__=='__main__':main()
