"""Emit one bounded exact Q218 coverage chunk. Does not compile Lean."""
from pathlib import Path
import argparse,json,hashlib,time,datetime
PIN='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
PINS={'Program.lean':'1157bf1604ef8d07ce2ae3156a2afe7617b4af84e235444c79bcbe2a34b0a58b','CheckCoverage64.lean':'8e9959c414cbef5aaa210161323e8a883b84a5283bdb923aaedf4ca2a0a9f249','Frame64SampleCoverage.lean':'1c589408c56b1d223a2d7effd48a567e4f9e4c500773c8c07d91b4fb6c18028b','Frame64ControlPacket.lean':'83d3d8140a737a17fe2cf37eed500d38a17f122fcf40cd5360d250ff054ebcb6'}
REUSE={i:f'Q218.Frame64ControlPacket.checked{i}' for i in [2,3,10,543,4701]}
REUSE.update({i:f'Q218.Frame64SampleCoverage.checked{i}' for i in [28,541,542]})
PHYSICAL=[6,2,0,4,3,7,8,5,1]
OPNAME={'CI':'inc','CD':'dec','CB':'breakTo','CC':'continueTo','CH':'halt'}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
opt=lambda n:'none' if n is None else f'(some {n})'
def main():
 a=argparse.ArgumentParser()
 for x in ['source','accepted-dir','out-dir']:a.add_argument('--'+x,type=Path,required=True)
 for x in ['start','count']:a.add_argument('--'+x,type=int,required=True)
 args=a.parse_args();started=time.monotonic()
 assert 1<=args.count<=8 and 0<=args.start<4702 and args.start+args.count<=4702
 assert args.source.stat().st_size<1048576 and sha(args.source)==PIN
 for name,pin in PINS.items():assert sha(args.accepted_dir/name)==pin,(name,'pin')
 rows=json.loads(args.source.read_text());assert len(rows)==4702
 tree={}
 for i,(path,op,arg) in enumerate(rows):
  assert path and len(path)<=37 and set(path)<={'0','1'} and op in OPNAME
  assert (arg is None if op=='CH' else type(arg)is int and (0<=arg<9 if op in ['CI','CD'] else arg>0))
  p=tree
  for bit in path:
   assert 'leaf'not in p
   p=p.setdefault(bit,{})
  assert not p;p['leaf']=i
 flat=[]
 def finish(p):
  if 'leaf'in p:
   assert len(p)==1;flat.append(p['leaf']);return p['leaf']
  assert set(p)=={'0','1'}
  first=finish(p['0']);finish(p['1']);p['first']=first;return first
 finish(tree);assert flat==list(range(4702))
 def lookup(path):
  p=tree
  for j,bit in enumerate(path):
   if 'leaf'in p:
    assert set(path[j:])<={'0'};return p['leaf']
   p=p[bit]
  return p['leaf']if 'leaf'in p else p['first']
 def succ(path):
  p=list(path)
  for j in range(len(p)-1,-1,-1):
   if p[j]=='0':p[j]='1';return ''.join(p)
   p[j]='0'
  return None
 def cut(path,bit,k):
  if k==0:return path
  for j in range(len(path)-1,-1,-1):
   if path[j]==bit:
    k-=1
    if k==0:return path[:j]
  raise AssertionError(('bad cut',path,bit,k))
 def after(path):
  s=succ(path);return None if s is None else lookup(s)
 plan=[]
 for i,(path,op,arg)in enumerate(rows):
  if op=='CI':dest=[after(path)]
  elif op=='CD':dest=[after(cut(path,'0',1)),after(path)]
  elif op=='CB':dest=[after(cut(path,'0',arg))]
  elif op=='CC':dest=[lookup(cut(path,'1',arg))]
  else:dest=[]
  assert all(d is None or 0<=d<4702 for d in dest)
  plan.append([i,path,op,arg,dest])
 assert sum(2 if r[2]=='CD' else 1 for r in plan)==6109
 selected=list(range(args.start,args.start+args.count));fresh=[i for i in selected if i not in REUSE]
 branches=sum(2 if rows[i][1]=='CD' else 1 for i in fresh);assert branches<=12,('reduce chunk size',branches)
 needed=set(fresh)
 for i in fresh:needed.update(0 if d is None else d for d in plan[i][4])
 name=f'Chunk{args.start:04d}_{args.start+args.count:04d}';ns='Q218.Coverage64.'+name
 out=['module','public import Q218.Frame64ControlPacket','','/-! One exact source interval. No global coverage claim. -/','@[expose] public section',f'namespace {ns}','open M6.Source M6.Runtime Q218.CheckCoverage64','open Q218.Frame64SampleCoverage (targetCheck_of_local)','','private theorem path_eq_of_nth (i : Index) (p : Path) (op : Op)','    (h : M6.Source.PathTrie.nthSite Q218.Program.trie i.val = some ⟨p, op⟩) :','    Q218.Program.path i = p := by','  have hp := Q218.Program.path_lookup i','  rw [h] at hp','  exact (Option.some.inj hp).symm','']
 for i in sorted(needed):
  p,op,arg=rows[i];bits=', '.join('true'if x=='1'else'false'for x in p);cmd=f'.{OPNAME[op]}'+(''if arg is None else f' {arg}')
  out += [f'def p{i} : Path := [{bits}]','',f'private theorem path{i}_exact : Q218.Program.path {i} = p{i} := by',f'  apply path_eq_of_nth {i} p{i} ({cmd})','  decide +kernel','']
 locals_=[]
 for i in selected:
  if i in REUSE:
   out += [f'theorem checked_{i} : checkAt 600 {i} = true := {REUSE[i]}',''];continue
  _,path,op,arg,dest=plan[i]
  if op=='CI':instruction=f'(.inc {arg} {opt(dest[0])})'
  elif op=='CD':instruction=f'(.dec {arg} {opt(dest[0])} {opt(dest[1])})'
  elif op=='CH':instruction='.halt'
  else:instruction=f'(.jump {opt(dest[0])})'
  targets=[]
  if op=='CH':
   lname=f'local_{i}_halt';locals_.append(lname)
   out += [f'theorem {lname} : Q218.CheckCoverage64.haltCheck 600 {i} = true := by','  unfold Q218.CheckCoverage64.haltCheck',f'  rw [path{i}_exact]','  decide +kernel','']
  else:
   for b,d in enumerate(dest):
    k=0 if d is None else d;br='none' if op!='CD' else f'some ({PHYSICAL[arg]}, '+('true)'if b==0 else'false)')
    e=f'(.inc {PHYSICAL[arg]})'if op=='CI'else f'(.dec {PHYSICAL[arg]})'if op=='CD'and b==1 else'.none';extra=1 if op=='CD'and b==1 else 0
    lname=f'local_{i}_{b}';tname=f'target_{i}_{b}';locals_.append(lname);target=f'targetCheck 600 {i} {opt(d)} {extra} {e} ({br})';targets.append((tname,target))
    out += [f'theorem {lname} : Q218.RuntimeContracts.check 600',f'    ⟨{br}, Q218.CheckCoverage64.rootFrame p{i},',f'      Q218.CheckCoverage64.rootFrame p{k} {extra} {e}⟩ = true := by','  decide +kernel','',f'private theorem {tname} : {target} = true := by',f'  apply targetCheck_of_local 600 {i} {opt(d)} {k} {extra} {e} ({br}) rfl',f'  · rw [path{k}_exact]; decide',f'  · rw [path{i}_exact, path{k}_exact]',f'    exact {lname}','']
  out += [f'private theorem code_{i} : codeAt {i} = some {instruction} := by','  unfold codeAt','  decide +kernel','',f'theorem checked_{i} : checkAt 600 {i} = true := by',f'  simp only [checkAt, code_{i}, Option.any_some]']
  if op=='CD':out += [f'  change ({targets[0][1]} && {targets[1][1]}) = true',f'  rw [{targets[0][0]}, {targets[1][0]}]','  rfl','']
  elif op=='CH':out += [f'  exact local_{i}_halt','']
  else:out += [f'  change {targets[0][1]} = true',f'  exact {targets[0][0]}','']
 stop=args.start+args.count;disj=' ∨ '.join(f'i.val = {j}'for j in selected)
 out += ['theorem checked_range (i : Index)',f'    (lo : {args.start} <= i.val) (hi : i.val < {stop}) : checkAt 600 i = true := by',f'  have hs : {disj} := by omega']
 if len(selected)==1:out += ['  have h0 := hs']
 else:out += ['  rcases hs with '+' | '.join(f'h{j}'for j in range(len(selected)))]
 for pos,i in enumerate(selected):
  lead='  'if len(selected)==1 else'  · ';indent='  'if len(selected)==1 else'    '
  out += [lead+f'have he : i = ({i} : Index) := Fin.ext h{pos}',indent+'subst i',indent+f'exact checked_{i}']
 out += ['','theorem coverage_range (i : Index)',f'    (lo : {args.start} <= i.val) (hi : i.val < {stop}) :','    ∃ code, resolveAt Q218.Program.sites i.val = some code ∧ Implements i code :=','  checked_at 600 i (checked_range i lo hi)','',f'end {ns}','']
 text='\n'.join(out);audit='module\npublic import '+ns+'\n'+''.join(f'#print axioms {ns}.{n}\n'for n in locals_+['checked_range','coverage_range'])
 assert len(text.encode())<=98304 and len(audit.encode())<=8192 and time.monotonic()-started<10
 args.out_dir.mkdir(parents=True,exist_ok=True)
 manifest={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'AUTHORED_NOT_COMPILED','source_sha256':PIN,'accepted_source_pins':PINS,'start':args.start,'stop':stop,'source_instruction_count':4702,'source_branch_count':6109,'all_resolved_plan_sha256':hashlib.sha256(json.dumps(plan,separators=(',',':')).encode()).hexdigest(),'selected_plan':[plan[i]for i in selected],'reused_checked_sites':[i for i in selected if i in REUSE],'new_runtime_branch_count':branches,'fuel':600,'frame':64,'module':ns,'module_sha256':hashlib.sha256(text.encode()).hexdigest(),'audit_sha256':hashlib.sha256(audit.encode()).hexdigest(),'scope':'One exact interval only; no global coverage/startup. Public path definitions prevent private constants escaping audited theorem types.'}
 files={name+'.lean':text,name+'Audit.lean':audit,name+'.json':json.dumps(manifest,indent=2)+'\n'}
 assert all(not(args.out_dir/f).exists()for f in files)
 for f,data in files.items():
  with (args.out_dir/f).open('x',encoding='utf-8',newline='\n')as handle:handle.write(data)
 print(json.dumps(manifest,indent=2))
if __name__=='__main__':main()
