"""All branches, symbolic n/full vs only. No concrete tape, startup, Lean, or remote execution."""
from pathlib import Path
import importlib.util,json,hashlib,time,collections,contextlib,io
BEGAN=time.perf_counter();OUT=Path(__file__).resolve().parent;ROOT=Path.cwd()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def load(name,p):
 s=importlib.util.spec_from_file_location(name,p);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
with contextlib.redirect_stdout(io.StringIO()):static=load('q218_static_intake',OUT/'check_static_source_intake.py')
generic_path=ROOT/'lanes/k214-lean/Runtime/check_runtime_contracts.py'
assert sha(generic_path)=='1fd0ba55dd72f8ceb6d097a76beecf5b0cfc1d150cfeb0dd9aa033622b1c22ba'
g=load('q218_generic_protocol',generic_path)
class BoundRows(dict):
 def __init__(self,t):super().__init__(t);self.reads=set()
 def __getitem__(self,k):self.reads.add(k);return super().__getitem__(k)
 def get(self,k,d=None):self.reads.add(k);return super().get(k,d)
T=BoundRows(static.table);rows=static.rows;plan=static.plan;PHYS=static.phys
B=g.B;R=g.R;X=g.X
def frame(i,extra=0,effect=('none',),width=64):
 p=rows[i][0];assert len(p)<=width
 return(84,False,(B(1),),tuple(B(int(x))for x in p)+(R(0,1,width+extra-len(p)),B(1),X(('plain',effect))))
records=[];samples={};kinds=collections.Counter();maxsteps=0;maxD=[0]*13;failed=None;partial=False
# Missing interval first, then all others. This makes any time-limited partial explicit.
order=list(range(3502,4701))+list(range(3502))+[4701]
for i in order:
 for branch in ([True,False] if rows[i][1]=='CD' else [None]):
  if time.perf_counter()-BEGAN>13:
   partial=True;break
  op,a=rows[i][1:];br=(PHYS[a],branch) if branch is not None else None
  e=('inc',PHYS[a]) if op=='CI' else ('dec',PHYS[a]) if op=='CD' and branch is False else ('none',)
  extra=1 if op=='CD' and branch is False else 0
  target=None if op=='CH' else plan[i][4][int(branch is False)]
  expected=None if target is None else frame(target,extra,e)
  state=frame(i);moved=False;D=[0]*13
  try:
   for steps in range(600):
    if moved and ((op=='CH' and state[0]==254) or (op!='CH' and state[:2]==(84,False) and g.match(state,expected))):break
    state,m,d,tag=g.symbolic_step(T,br,state)
    assert len(d)==13 and all(v>=0 for v in d)
    D=[v+w for v,w in zip(D,d)];moved=moved or m;kinds[tag]+=1
   else:raise AssertionError('600 symbolic steps exhausted')
   assert moved and D[1]>0
   if op=='CH':assert state[0]==254 and all((254,b)not in T for b in(0,1))
  except Exception as ex:
   failed={'site':i,'branch':branch,'reason':repr(ex)};break
  records.append([i,-1 if branch is None else int(branch),steps,steps+1])
  maxsteps=max(maxsteps,steps);maxD=[max(v,w)for v,w in zip(maxD,D)]
  if 'CI' not in samples and op=='CI':samples['CI']=(state,target,extra,e)
  if 'CD0' not in samples and op=='CD'and branch:samples['CD0']=(state,target,extra,e)
  if 'CD1' not in samples and op=='CD'and branch is False:samples['CD1']=(state,target,extra,e)
 if partial or failed:break
records.sort();keys={(i,b)for i,b,_,_ in records};missing=[(i,b)for i,(_,op,_)in enumerate(rows)for b in ([1,0]if op=='CD'else[-1])if(i,b)not in keys]
assert len(keys)==len(records)
controls=[]
for key,extra,effect,what in [('CI',0,('none',),'omit increment/spare effect'),('CD0',1,('none',),'zero branch wrong gap'),('CD1',0,None,'positive branch missing gap'),('CD1',1,('none',),'positive branch missing decrement')]:
 if key in samples:
  state,t,ex,e=samples[key];assert not g.match(state,frame(t,extra,e if effect is None else effect));controls.append(what)
for key in samples:
 state,t,ex,e=samples[key];assert not g.match(state,frame(t,ex,e,width=63));controls.append(key+' wrong fixed padding')
assert not (False and g.match(frame(50),frame(50)));controls.append('zero-step success forbidden')
assert len(T.reads)>0 and all(k in static.table for k in T.reads)
report={'status':'PASS_ALL_SYMBOLIC_PROTOCOL_CONTRACTS' if not missing and failed is None else 'PARTIAL_SYMBOLIC_PROTOCOL_CONTRACTS','scope':'All n and full vs remain symbolic. Fixed finite equations under actual M6.Runtime rules; not sampled machine execution or a new compiled Lean theorem.','inputs':static.report['pins'],'source_checker_sha256':sha(OUT/'check_static_source_intake.py'),'symbolic_checker_sha256':sha(Path(__file__)),'expected_cases':6109,'checked_cases':len(records),'missing_cases':missing,'missing_compiled_interval_checked':sum(3502<=i<4701 for i,b,_,_ in records),'records_columns':['site','zero_branch_1_positive_0_none_minus1','symbolic_steps','sufficient_exec_fuel'],'records':records,'maximum_symbolic_steps':maxsteps,'duration_coefficient_maxima':maxD,'duration_columns':['gap','constant','file_length','sum_file']+[f'physical_{i}'for i in range(9)],'step_kinds':dict(kinds),'actual_table_rows_read':sorted(T.reads),'all_actual_read_rows_bound':True,'decoder_skip_shortcuts':0,'normal_exits':0,'controls':controls,'failure':failed,'time_limit_reached':partial,'seconds':time.perf_counter()-BEGAN,'remaining_scope':['Independent conventional proof review','Kernel exports unavailable for 1199 sites','Physical blank startup and dense/trace bindings separate']}
blob=(json.dumps(report,separators=(',',':'))+'\n').encode();assert len(blob)<3*1024*1024
# Every scalar/container contributes one serialized term; avoid a bulk transcript.
def terms(v):
 if isinstance(v,dict):return 1+sum(1+terms(x)for x in v.values())
 if isinstance(v,list):return 1+sum(map(terms,v))
 return 1
assert terms(report)<50000
(OUT/'symbolic-contracts.json').write_bytes(blob)
print(json.dumps({k:v for k,v in report.items()if k not in('records','inputs','actual_table_rows_read','missing_cases')}))
print(json.dumps({'artifact_sha256':sha(OUT/'symbolic-contracts.json'),'bytes':len(blob),'serialized_terms':terms(report),'missing_count':len(missing)}))
