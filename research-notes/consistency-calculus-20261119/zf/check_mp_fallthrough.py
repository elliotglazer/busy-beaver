"""All-source symbolic runtime and exact blank-prefix check for semantic206.
Uses the same source-reviewed M6 symbolic executor as accepted207 baseline.
"""
from pathlib import Path
from types import SimpleNamespace
import json,time,hashlib,sys,argparse
sys.path.insert(0,r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/emitter-sharing')
R=Path(__file__).resolve().parent
parser=argparse.ArgumentParser();parser.add_argument('--stem',default='mp-fallthrough206');args=parser.parse_args();stem=args.stem
ns={'__file__':str(R/'full_runtime_baseline.py')}
exec(compile((R/'full_runtime_baseline.py').read_text().split('start=time.monotonic();fail=[]')[0],'setup','exec'),ns)
read,base,native,rt,physical,ENTRY,HALT=[ns[x]for x in('read','base','native','rt','physical','ENTRY','HALT')]
native_pinned=native
native=lambda q:native_pinned(q)if q<=209 else q+1000
receipt=json.loads((R/(stem+'-receipt.json')).read_text());names={int(k):v for k,v in receipt['native_to_dense'].items()};inv={v:k for k,v in names.items()}
candidate={(inv[q],b):(w,d,inv[t])for(q,b),(w,d,t)in read(R/(stem+'.tm')).items()}
T={(native(q),b):(w,d,native(t))for(q,b),(w,d,t)in candidate.items()};rt['b']=SimpleNamespace(T=T)
BIT,RUN,BOX,NONE,step,norm,normL=[rt[x]for x in('BIT','RUN','BOX','NONE','step','norm','normL')]
import source_language as s
rows=json.loads((R/(stem+'.sites.json')).read_text());graph=s.graph_intervals(rows);assert graph==s.graph_arithmetic(rows)[0]
began=time.monotonic();checked=0;maxsteps=0;fail=[];interior=0;interior_states=[];used_rows=set()
for i,(path,op,arg)in enumerate(rows):
 for zero in([True,False]if op=='CD'else[None]):
  br=(physical[arg],zero)if zero is not None else None
  eff=('inc',physical[arg])if op=='CI'else('dec',physical[arg])if op=='CD'and zero is False else('none',)
  extra=1 if op=='CD'and zero is False else 0
  targets=graph[i][1];dest=None if not targets else targets[0 if zero is not False else 1]
  target=None if dest is None else norm(tuple(BIT(int(x))for x in rows[dest][0])+(RUN(0,1,48+extra-len(rows[dest][0])),BIT(1),BOX(('plain',eff))))
  state=(ENTRY,False,(BIT(1),),tuple(BIT(int(x))for x in path)+(RUN(0,1,48-len(path)),BIT(1),BOX(NONE)));moved=False;prev=False
  try:
   for tick in range(3000):
    if moved and op=='CH'and state[0]==HALT:break
    if moved and state[:2]==(ENTRY,False)and normL(state[2])==normL((BIT(1),))and norm(state[3])==target:break
    if moved and state[0]==ENTRY and not prev:
     interior+=1;interior_states.append({'site':i,'branch':zero,'tick':tick,'state':state})
    prev=state[0]==ENTRY;used=[];state,m=step(state,br,used);used_rows.update(used);moved|=m
   else:raise ValueError('fuel')
   checked+=1;maxsteps=max(maxsteps,tick)
  except Exception as ex:
   fail.append({'site':i,'path':path,'op':op,'zero':zero,'error':repr(ex)})
   if len(fail)>=10:break
 if len(fail)>=10:break
runtime={'status':'PASS'if not fail else'FAIL','cases_checked':checked,'expected_cases':sum(2 if op=='CD'else 1 for p,op,a in rows),'max_symbolic_steps':maxsteps,'interior_entries':interior,'failures':fail,'seconds':time.monotonic()-began,'arbitrary_gap_and_valid_register_file':True}
(R/(stem+'-interior.json')).write_text(json.dumps(interior_states,separators=(',',':'))+'\n')
oracle=json.loads(Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/formula-encoding/pa196-backend/native-box-protected-rows.json').read_text())['rows']
oracle_mismatch=[]
for row in oracle:
 k=(row['q'],row['read']);v=(row['write'],row['direction'],row['target'])
 if T.get(k)!=v:oracle_mismatch.append([k,v,T.get(k)])
 used_rows.add(k)
inverse_native={native(q):q for q,b in candidate}
unused=sorted([inverse_native[q],b]for q,b in T if(q,b)not in used_rows)
(R/(stem+'-unused-valid-rows.json')).write_text(json.dumps({'scope':'Unused in complete symbolic primitive replay and unchanged oracle row set; candidate synthesis filter only','oracle_table_mismatches':oracle_mismatch,'unused_source_native_rows':unused},indent=2)+'\n')
print(json.dumps(runtime),flush=True)
def tick(tab,q,h,tape):
 b=int(h in tape);w,d,q=tab[q,b]
 if w:tape.add(h)
 else:tape.discard(h)
 return q,h+d
q=h=0;tape=set()
for n in range(58616):q,h=tick(base,q,h,tape)
reference=(q,h,set(tape));assert q==74
q=h=0;tape=set();matched=None;last=(q,h,len(tape))
for n in range(200001):
 if(q,h,tape)==reference:matched=n;break
 if q==209:break
 q,h=tick(candidate,q,h,tape);last=(q,h,len(tape))
startup={'baseline_steps':58616,'candidate_steps':matched,'exact_whole_configuration_match':matched is not None,'halted':q==209,'halt_step':n if q==209 else None,'last_state_head_ones':last,'baseline_state_head_ones':[reference[0],reference[1],len(reference[2])],'checked_step_bound':200000}
out={'candidate_sha256':hashlib.sha256((R/(stem+'.tm')).read_bytes()).hexdigest(),'source_sha256':hashlib.sha256((R/(stem+'.sites.json')).read_bytes()).hexdigest(),'runtime':runtime,'startup':startup,'status':'PHYSICAL_CHECKS_PASS'if not fail and matched is not None else'INCOMPLETE_OR_FAILED','semantic_calibration':'pending'}
(R/(stem+'-physical.json')).write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(startup))
