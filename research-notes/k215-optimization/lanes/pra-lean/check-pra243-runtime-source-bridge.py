"""Bounded PRA243 all-natural symbolic contracts. No Lean build or source edits."""
from pathlib import Path
import sys,json,re,hashlib,time,collections,importlib.util,datetime
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[2]
OUT=Path(__file__).resolve().parent
SOURCE=ROOT/'lanes/emitter-sharing/pra-next/pra243-S-L/source.sites.json'
TABLE=ROOT/'lanes/emitter-sharing/pra-next/pra243-S-L/machine.native.tm'
STARTUP=ROOT/'lanes/emitter-sharing/pra-next/pra243-S-L/startup.json'
DENSE=ROOT/'lanes/emitter-sharing/pra-next/pra243-S-L/machine.tm'
BASE=ROOT/'lanes/bb196-lean-build/pa196'
PHYS=[6,2,0,4,3,7,8,5,1]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def load_module(name,p):
 spec=importlib.util.spec_from_file_location(name,p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
def table(p):
 d={}
 for l in p.read_text(encoding='utf-8').splitlines():
  if l.startswith('#!'):continue
  q,b,w,dr,t=l.split();k=(int(q),int(b));assert k not in d;d[k]=(int(w),dr=='R',int(t))
 return d

def main():
 began=time.perf_counter()
 assert sha(SOURCE)=='6d2d4d39ebfee6996ddc8a37c01748b3f27720a5f5c8ca229d146d888112ed6c'
 assert sha(TABLE)=='eafd9711fb2b8d4e281e10e3d738f56d303d970200c61e6618028baf759cb14d'
 assert sha(STARTUP)=='f9d8981b56c9e858e24935e6527b405a9999bf8b2c1804b2d38efb65b578e131'
 rows=json.loads(SOURCE.read_text(encoding='utf-8'));T=table(TABLE)
 labels={q for q,b in T};assert len(labels)==243 and set(T)=={(q,b)for q in labels for b in(0,1)} and 254 not in labels
 assert all((84,b)in T for b in(0,1))
 native=(BASE/'M6/Native.lean').read_text(encoding='utf-8')
 states=list(map(int,re.search(r'def boxStates : List Nat :=\s*\[([^]]+)\]',native)[1].split(',')))
 protected=[(q,b)for q in states for b in(0,1)if b or q not in(113,198)]
 reference=(BASE/'M6/Reference230.lean').read_text(encoding='utf-8')
 body=reference.split('def table230 : List (Row × Row) := [',1)[1].split(']',1)[0]
 rs=re.findall(r'\(some \((true|false), (true|false), (\d+)\), some \((true|false), (true|false), (\d+)\)\)',body)
 assert len(rs)==230
 ref={(q,b):(int(r[3*b]=='true'),r[3*b+1]=='true',int(r[3*b+2]))for q,r in enumerate(rs)for b in(0,1)}
 assert len(protected)==44 and all(T[k]==ref[k]for k in protected)
 assert T[198,0]==(1,False,40)
 # Generic one-step mechanics adapted from EFA checker809544a650a33bc871274cd637ff0f3495de59fc2c3dea7985729f309e113558.
 # Read both pinned operational implementations. Use only their generic one-step functions.
 sys.path.insert(0,str(ROOT/'lanes/formula-encoding/pa196-backend'))
 import runtime_footprint as rt
 assert sha(Path(rt.__file__))=="03498df399102a943cb5954cc3a8a92fc9cf42390f884328b817dae3eb476a05"
 rt.b.T={k:(w,1 if d else -1,t)for k,(w,d,t)in T.items()}
 generic_path=ROOT/'lanes/k214-lean/Runtime/check_runtime_contracts.py'
 assert sha(generic_path)=='1fd0ba55dd72f8ceb6d097a76beecf5b0cfc1d150cfeb0dd9aa033622b1c22ba'
 generic=load_module('pra_generic_runtime',generic_path)
 def frame(i,extra=0,effect=('none',),width=64):
  path=rows[i][0];assert len(path)<=width
  return(84,False,(rt.BIT(1),),tuple(rt.BIT(int(x))for x in path)+(rt.RUN(0,1,width+extra-len(path)),rt.BIT(1),rt.BOX(('plain',effect))))
 def match(s,t):return generic.match(s,t)
 def locate(p):
  for i,(path,_,_)in enumerate(rows):
   if path.startswith(p)or(p.startswith(path)and all(b=='0'for b in p[len(path):])):return i
  raise AssertionError(('unresolved',p))
 def cut(p,b,k):
  if k==0:return p
  for j in range(len(p)-1,-1,-1):
   if p[j]==b:
    k-=1
    if k==0:return p[:j]
  raise AssertionError(('malformed cut',p,b,k))
 def after(p):
  j=p.rfind('0')
  if j<0:return None
  return locate(p[:j]+'1'+'0'*(len(p)-j-1))
 resolved=[]
 for p,op,a in rows:
  assert op in('CI','CD','CC','CB','CH')
  if op in('CI','CD'):assert 0<=a<9
  ds=[after(p)]if op=='CI'else[after(cut(p,'0',1)),after(p)]if op=='CD'else[after(cut(p,'0',a))]if op=='CB'else[locate(cut(p,'1',a))]if op=='CC'else[]
  assert all(i is not None and 0<=i<len(rows)for i in ds),'no source exit or malformed successor'
  resolved.append(ds)
 intervals=rt.b.s.graph_intervals(rows);arith,_=rt.b.s.graph_arithmetic(rows)
 assert intervals==arith and all(ds==intervals[i][1]for i,ds in enumerate(resolved))
 assert len(rows)==3954 and max(len(p)for p,_,_ in rows)==40
 records=[];kinds=collections.Counter();step_kinds=collections.Counter();samples={};maxsteps=0;readrows=set()
 for i,(path,op,a)in enumerate(rows):
  for branch in([True,False]if op=='CD'else[None]):
   br=(PHYS[a],branch)if branch is not None else None
   effect=('inc',PHYS[a])if op=='CI'else('dec',PHYS[a])if op=='CD'and branch is False else('none',)
   extra=1 if op=='CD'and branch is False else 0
   dest=-1 if op=='CH'else resolved[i][int(branch is False)]
   want=None if op=='CH'else frame(dest,extra,effect)
   s=frame(i);moved=False;D=[0]*13
   for ticks in range(700):
    if moved and ((op=='CH'and s[0]==254)or(op!='CH'and match(s,want))):break
    read=[];old,oldm=rt.step(s,br,read);readrows.update(read)
    nxt,m,d,tag=generic.symbolic_step(T,br,s)
    assert nxt==old and m==oldm,('two-port mismatch',i,ticks)
    s=nxt;moved|=m;D=[x+y for x,y in zip(D,d)];step_kinds[tag]+=1
   else:raise AssertionError(('contract fuel',i,branch))
   assert moved and D[1]>0 and all(x>=0 for x in D)
   if op=='CH':assert ticks==3 and s[0]==254
   records.append([i,-1 if branch is None else int(branch),dest,-1 if op=='CH'else extra,ticks,ticks+1,D])
   maxsteps=max(maxsteps,ticks);kinds[(op,branch)]+=1
   if i==50 or op=='CI'and 'CI'not in samples:samples[(i,branch)if i==50 else'CI']=(s,dest,extra,effect,D)
   assert time.perf_counter()-began<24,'24-second bounded symbolic check'
 assert len(records)==5117 and maxsteps<700
 # Concrete, finite startup evidence; distinct from the all-natural case proof above.
 boot=json.loads(STARTUP.read_text(encoding='utf-8'));vs=boot['complete_frame']['physical_file']
 assert vs[:9]==[0,0,0,0,0,0,4,0,0]and len(vs)>=10 and all(v==1 for v in vs[9:])
 assert [vs[j]for j in PHYS]==[4]+[0]*8
 assert rows[50]==['101010010000','CD',1]and boot['gap_marker']==77
 right=[int(b)for b in rows[50][0]]+[0]*(77-len(rows[50][0]))+[1]
 for v in vs:right += [0]+[1]*(v+1)
 expected={-1}|{i for i,b in enumerate(right)if b}
 assert sorted(expected)==boot['complete_frame']['relative_ones']
 q,h,tape,used=74,0,set(),set()
 checkpoints=[[0,q,h,[]]]
 for t in range(128704):
  key=q,int(h in tape);assert key in T;used.add(key);w,dr,q=T[key]
  if w:tape.add(h)
  else:tape.discard(h)
  h+=1 if dr else -1
  if (t+1)%256==0 or t+1==128704:checkpoints.append([t+1,q,h,sorted(tape)])
 assert q==84 and h==-2 and {x-h for x in tape}==expected
 assert sorted(used)==[tuple(k)for k in boot['used_rows']]
 assert boot['steps']==128704 and boot['head']==h and boot['source_ordinal']==50
 checkpoint_data={'format':'pra243-literal-startup-checkpoints-v1','scope':'Exact finite literal execution evidence, not a Lean theorem','native_sha256':sha(TABLE),'source_sha256':sha(SOURCE),'record_columns':['elapsed_steps','native_state','absolute_head','absolute_one_positions'],'records':checkpoints,'final_frame':{'source_site':50,'gap':13,'physical_file':vs,'relative_one_positions':sorted(expected)}}
 cp_bytes=(json.dumps(checkpoint_data,separators=(',',':'))+'\n').encode('utf-8');assert len(cp_bytes)<3*1024**2
 cp_path=OUT/'pra243-startup-checkpoints.json';cp_path.write_bytes(cp_bytes)
 # Exact rooted relabeling; every retained state has both rows.
 ordered=[74]+sorted(labels-{74});label=dict(enumerate(ordered));label[243]=254
 dense=table(DENSE)
 assert set(dense)=={(q,b)for q in range(243)for b in(0,1)}
 for (q,b),(w,d,z)in dense.items():assert T[label[q],b]==(w,d,label[z])
 assert label[0]==74 and label[243]==254 and len(set(label.values()))==244
 reach={74};todo=[74]
 for q in todo:
  for b in(0,1):
   z=T[q,b][2]
   if z!=254 and z not in reach:reach.add(z);todo.append(z)
 assert reach==labels
 # Pins identify the exact frozen definitions. Literal row extraction is a supplementary identity check.
 meaning=ROOT/'lanes/champion-lean-build/project/Champion/PRA243/Meaning.lean'
 assert sha(meaning)=="4a42a573f519c809de9b7aa8bdb347468ce1ea210786d155b5084101f7ca8fb2"
 leaf=load_module("pra_runtime_leaf",OUT/"check-pra243-runtime-leaf.py")
 assert sha(OUT/"check-pra243-runtime-leaf.py")=="4c88472b1eca842c1858e0bd600d19fbec51f504d0bed5de5a82c072c802f765"
 assert leaf.frozen(meaning.read_text(encoding="utf-8"))==dense
 # Six negative controls target actual affine endpoints, not sampled files.
 negatives=[]
 for key,alter,description in [((50,True),lambda d,e,f:frame(d,e,f,48),'wrong48-cell header'),((50,True),lambda d,e,f:frame(d,1,f),'wrong zero-branch gap'),((50,True),lambda d,e,f:frame(d,e,('inc',PHYS[1])),'wrong zero-branch file effect'),((50,False),lambda d,e,f:frame(d,0,f),'omitted positive gap'),((50,False),lambda d,e,f:frame(d,e,('none',)),'omitted decrement'),('CI',lambda d,e,f:frame(d,e,('none',)),'omitted increment and spare')]:
  s,d,e,f,D=samples[key];assert not match(s,alter(d,e,f));negatives.append(description)
 inputs=[SOURCE,TABLE,DENSE,STARTUP,meaning,cp_path,Path(__file__),OUT/'check-pra243-runtime-leaf.py',generic_path,Path(rt.__file__),Path(rt.b.s.__file__),ROOT/'review/k214-literal-runtime-independent-review.txt']+[BASE/p for p in['M6/Runtime.lean','M6/Native.lean','M6/Reference230.lean','M6/Zip.lean','M6/Source/Syntax.lean','M6/Source/Semantics.lean','M6/Source/PhysicalRegisters.lean','M6/Source/FileInvariant.lean','PA196/Frame.lean']]
 result={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'PASS_FINITE_SYMBOLIC_CONTRACT_EVIDENCE','scope':'PRA243 exact whole-dispatch symbolic endpoints for arbitrary gap and complete physical files, plus finite exact startup and literal rooted relabeling. Not a Lean theorem. All-run proof is separate.','pins':[{'path':str(p.relative_to(ROOT)).replace('\\','/'),'sha256':sha(p)}for p in inputs],'source_sites':3954,'runtime_cases':5117,'frame_width':64,'maximum_path':40,'protected_rows':44,'append_one_tail':True,'all_resolve_valid':True,'normal_exits':0,'decoder_skips':0,'max_symbolic_steps':maxsteps,'opcode_cases':{str(k):v for k,v in kinds.items()},'symbolic_step_kinds':dict(step_kinds),'runtime_read_rows':len(readrows),'startup':{'steps':128704,'source_site':50,'gap':13,'path':rows[50][0],'physical_file':vs,'file_length':len(vs),'spares':len(vs)-9,'logical_registers':[vs[j]for j in PHYS],'native_state':84,'head':-2,'full_nonblank_cells':len(expected)},'relabel':{'working_states':243,'rows':486,'root':74,'halt':254,'dense_halt':243,'reachable_states':len(reach)},'startup_checkpoints':{'count':len(checkpoints),'sha256':sha(cp_path),'bytes':len(cp_bytes)},'first_site_contracts':{str(k):{'target':samples[k][1],'extra':samples[k][2],'effect':samples[k][3],'duration_coeffs':samples[k][4]}for k in[(50,True),(50,False)]},'negative_controls':negatives,'seconds':time.perf_counter()-began,'record_columns':['site','zero_branch_minus1_none','target_minus1_halt','extra_minus1_halt','symbolic_steps','exec_fuel','duration_coefficients'],'duration_columns':['gap','constant','file_length','sum_file']+[f'physical_{i}'for i in range(9)],'records':records}
 encoded=(json.dumps(result,separators=(',',':'))+'\n').encode('utf-8');assert len(encoded)<1024*1024
 out=OUT/'pra243-runtime-source-contracts.json';out.write_bytes(encoded)
 print(json.dumps({k:v for k,v in result.items()if k not in('records','pins','symbolic_step_kinds')},indent=2));print('packet',len(encoded),sha(out))
if __name__=='__main__':main()
