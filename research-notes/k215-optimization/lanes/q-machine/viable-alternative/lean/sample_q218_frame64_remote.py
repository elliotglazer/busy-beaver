"""AWS-only bounded Q218 frame64 sample; never run a full local sweep."""
from pathlib import Path
from types import SimpleNamespace
import argparse, ast, hashlib, json, time, datetime
SPIN='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
TPIN='c9f62f6f88158b5c64a40d0b699f9313e19ea14a9c81e6a85f74502088970b8f'
RPIN='03498df399102a943cb5954cc3a8a92fc9cf42390f884328b817dae3eb476a05'
MAX_CASES=48
MAX_TICKS=600
MAX_SECONDS=15

def pinned(path,pin,limit):
 data=path.read_bytes();assert len(data)<=limit
 assert hashlib.sha256(data).hexdigest()==pin
 return data

def select_cases(rows):
 out=[];seen=set()
 def add(i,why):
  branches=(True,False)if rows[i][1]=='CD'else(None,)
  for branch in branches:
   key=i,branch
   if key not in seen and len(out)<MAX_CASES:
    seen.add(key);out.append((i,branch,why))
 add(28,'same source site as accepted frame38 reference')
 first={}
 for i,(_,op,arg)in enumerate(rows):first.setdefault((op,arg),i)
 for key,i in first.items():add(i,'first occurrence of '+str(key))
 # Cover the deepest occurrence of each operation, including the max depth37.
 for op in ('CI','CD','CB','CC','CH'):
  i=max((i for i,r in enumerate(rows)if r[1]==op),key=lambda i:len(rows[i][0]))
  add(i,'deepest '+op)
 for i in range(25,32):add(i,'source fetch boundary')
 assert len(out)<=MAX_CASES
 covered={(rows[i][1],rows[i][2])for i,branch,why in out}
 assert covered==set(first)
 return out

def successor(p):
 bits=list(p)
 for i in range(len(bits)-1,-1,-1):
  if bits[i]=='0':bits[i]='1';return ''.join(bits)
  bits[i]='0'
 return None

def cut(p,bit,k):
 if k==0:return p
 for i in range(len(p)-1,-1,-1):
  if p[i]==bit:
   k-=1
   if k==0:return p[:i]
 raise ValueError(('invalid cut',p,bit,k))

def locate(rows,p):
 for i,(q,op,arg)in enumerate(rows):
  if q.startswith(p)or(p.startswith(q)and set(p[len(q):])<={'0'}):return i
 raise ValueError(('unresolved prefix',p))

def next_index(rows,i,branch):
 p,op,arg=rows[i]
 def after(q):
  s=successor(q)
  return 0 if s is None else locate(rows,s)
 if op=='CI':return after(p)
 if op=='CD':return after(cut(p,'0',1))if branch else after(p)
 if op=='CB':return after(cut(p,'0',arg))
 if op=='CC':return locate(rows,cut(p,'1',arg))
 assert op=='CH';return None

def main():
 a=argparse.ArgumentParser();a.add_argument('--source',type=Path,required=True);a.add_argument('--table',type=Path,required=True);a.add_argument('--runtime-source',type=Path,required=True);a.add_argument('--output',type=Path,required=True)
 args=a.parse_args();begun=time.monotonic();deadline=begun+MAX_SECONDS
 rows=json.loads(pinned(args.source,SPIN,1048576));raw=pinned(args.table,TPIN,32768);runtime=pinned(args.runtime_source,RPIN,131072)
 assert len(rows)==4702 and max(len(x[0])for x in rows)==37
 T={}
 for line in raw.decode().splitlines():
  if not line or line.startswith('#'):continue
  q,b,w,d,t=line.split();key=int(q),int(b);assert key not in T
  T[key]=int(w),1 if d=='R'else-1,int(t)
 assert len(T)==436 and not any(q==254 for q,b in T)
 # Reuse only exact pinned pure symbolic primitives; do not import baseline.
 constants={'BIT','RUN','BOX','NONE','physical','sk'}
 functions={'norm','normL','oracle','step'}
 selected=[];seen=set()
 for node in ast.parse(runtime.decode()).body:
  if isinstance(node,ast.Assign)and len(node.targets)==1 and isinstance(node.targets[0],ast.Name)and node.targets[0].id in constants:
   selected.append(node);seen.add(node.targets[0].id)
  elif isinstance(node,ast.FunctionDef)and node.name in functions:
   selected.append(node);seen.add(node.name)
 assert seen==constants|functions
 env={'b':SimpleNamespace(T=T)}
 exec(compile(ast.Module(body=selected,type_ignores=[]),str(args.runtime_source),'exec'),env)
 BIT,RUN,BOX=env['BIT'],env['RUN'],env['BOX'];norm,normL=env['norm'],env['normL']
 cases=select_cases(rows);results=[]
 for i,branch,why in cases:
  if time.monotonic()>deadline:break
  path,op,arg=rows[i];target=next_index(rows,i,branch)
  br=(env['physical'][arg],branch)if branch is not None else None
  effect=('inc',env['physical'][arg])if op=='CI'else('dec',env['physical'][arg])if op=='CD'and branch is False else('none',)
  targets={}
  if target is not None:
   dest=rows[target][0]
   for extra in range(5):
    right=tuple(BIT(int(x))for x in dest)+(RUN(0,1,64+extra-len(dest)),BIT(1),BOX(('plain',effect)))
    targets[norm(right)]=extra
  state=(84,False,(BIT(1),),tuple(BIT(int(x))for x in path)+(RUN(0,1,64-len(path)),BIT(1),BOX(env['NONE'])))
  moved=False;result={'site':i,'path':path,'op':[op,arg],'branch':branch,'target':target,'reason':why,'status':'FAIL'}
  try:
   for tick in range(MAX_TICKS+1):
    if time.monotonic()>deadline:raise TimeoutError('bounded sample deadline')
    if moved and op=='CH'and state[0]==254:
     result.update(status='PASS',symbolic_steps=tick,halt_state=254);break
    if moved and state[:2]==(84,False)and normL(state[2])==normL((BIT(1),))and norm(state[3])in targets:
     result.update(status='PASS',symbolic_steps=tick,extra_gap=targets[norm(state[3])]);break
    if tick==MAX_TICKS:raise TimeoutError('per-case symbolic fuel')
    state,progress=env['step'](state,br,[]);moved|=progress
  except Exception as ex:result['error']=str(ex)
  results.append(result)
 failures=[r for r in results if r['status']!='PASS']
 status='PASS_REPRESENTATIVE_FRAME64_SAMPLE'if len(results)==len(cases)and not failures else'INCOMPLETE_OR_FAILED_SAMPLE'
 output={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':status,'source_sha256':SPIN,'native_sha256':TPIN,'runtime_sha256':RPIN,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'frame':64,'cases_selected':len(cases),'cases_completed':len(results),'max_cases':MAX_CASES,'per_case_fuel':MAX_TICKS,'time_limit_seconds':MAX_SECONDS,'seconds':time.monotonic()-begun,'cases':results,'scope':'Untrusted bounded representative symbolic check at exact frame64. No complete coverage, kernel proof, arbitrary prefix transport or final theorem.'}
 assert not args.output.exists()
 args.output.write_text(json.dumps(output,indent=2)+'\n',encoding='utf-8')
 print(json.dumps({k:v for k,v in output.items()if k!='cases'}));print('failures',json.dumps(failures))
 if status!='PASS_REPRESENTATIVE_FRAME64_SAMPLE':raise SystemExit(1)
if __name__=='__main__':main()
