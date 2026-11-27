"""Pure decoder rotations with exact source CFG preservation."""
from pathlib import Path
from collections import defaultdict
import sys,json,re,hashlib,time
R=Path(__file__).resolve().parent
sys.path.insert(0,r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/emitter-sharing')
import source_language as s
ns={'__file__':str(R/'source_restricted_fold.py')};exec(compile((R/'source_restricted_fold.py').read_text().split('trials=[];folds=[];start=time.monotonic()')[0],'source','exec'),ns)
base=ns['base'];nodes=ns['nodes'];paths=ns['paths']
rows=[]
for p,raw in paths:
 if raw=='.halt':op,arg='CH',None
 else:
  m=re.fullmatch(r'\(\.(inc|dec|breakTo|continueTo) (\d+)\)',raw);op={'inc':'CI','dec':'CD','breakTo':'CB','continueTo':'CC'}[m[1]];arg=int(m[2])
 rows.append([p,op,arg])
tree=s.tree(rows);cfg=s.graph_intervals(rows);assert cfg==s.graph_arithmetic(rows)[0]
groups=defaultdict(set);prefixes=defaultdict(list);fail=[];at={}
def visit(node,p,q):
 if s.leaf(node):return
 groups[q].add(node);prefixes[q].append(p);at[p]=q
 for b in(0,1):
  if s.leaf(node[b]):continue
  tape={-1:1,**{i:int(v)for i,v in enumerate(p+str(b))}};before=tape.copy();h=len(p);z=q
  for _ in range(100):
   if h==len(p)+1:break
   if h not in tape:raise ValueError(('unknownprefix',p,q,b,h))
   w,d,z=base[z,tape[h]];tape[h]=w;h+=d
  else:raise ValueError('prefix timeout')
  assert tape==before and h==len(p)+1,(p,q,b,h)
  visit(node[b],p+str(b),z)
visit(tree,'',74)
(R/'zf-source-sites.json').write_bytes(s.compact(rows))
parents=defaultdict(list)
for k,(w,d,t)in base.items():parents[t].append(k)
pure={q for q in groups if all(base[q,b][:2]==(b,1)for b in(0,1))}
results=[];eligible=[]
for q in sorted(pure):
 for side in(0,1):
  r=base[q,side][2]
  if r not in pure or len(groups[q])!=1 or len(groups[r])!=1:continue
  if parents[r]!=[(q,side)]:continue
  n=next(iter(groups[q]));rn=next(iter(groups[r]));assert n[side]==rn
  A,B,C=(n[0],rn[0],rn[1])if side==1 else(rn[0],rn[1],n[1])
  if not all(s.boundary(x)==(0,0,False)for x in(A,B,C)):continue
  eligible.append((q,r,side,len(prefixes[q]),[s.metrics(x)['leaf_occurrences']for x in(A,B,C)]))
  a,b,c=(base[q,0][2],base[r,0][2],base[r,1][2])if side==1 else(base[r,0][2],base[r,1][2],base[q,1][2])
  childrows=((0,1,a),(1,1,b))if side==1 else((0,1,b),(1,1,c))
  matches=[p for p in pure-{q,r}if tuple(base[p,b]for b in(0,1))==childrows]
  for p in matches:
   repl=((A,B),C)if side==1 else(A,(B,C));newtree=tree
   for prefix in sorted(prefixes[q],key=len,reverse=True):newtree=s.replace(newtree,prefix,repl)
   newrows=s.sites(newtree)
   try:assert newrows and [x[1:]for x in newrows]==[x[1:]for x in rows];assert s.graph_intervals(newrows)==cfg==s.graph_arithmetic(newrows)[0]
   except Exception:continue
   T={k:v for k,v in base.items()if k[0]!=r}
   T[q,0]=(0,1,p if side==1 else a);T[q,1]=(1,1,c if side==1 else p)
   assert all(z!=r for w,d,z in T.values())
   states=sorted({z for z,b in T});names={z:i for i,z in enumerate(states)};names[209]=len(states)
   ident=f'rotation-q{q}-r{r}-p{p}-s{side}';table=R/(ident+'.tm');table.write_text(''.join(f'{names[z]} {b} {w} {"R"if d==1 else"L"} {names[t]}\n'for(z,b),(w,d,t)in sorted(T.items())))
   src=R/(ident+'.json');src.write_bytes(s.compact(newrows))
   results.append({'id':ident,'q':q,'r':r,'p':p,'side':side,'source_replacements':prefixes[q],'source_CFG_equal':True,'states':len(states),'native_to_dense':names,'table_sha256':hashlib.sha256(table.read_bytes()).hexdigest()})
report={'decoder_state_roles':len(groups),'pure_states':len(pure),'aliased_role_states':{str(q):len(v)for q,v in groups.items()if len(v)>1},'eligible_rotation_patterns':eligible,'candidates':results}
(R/'source-rotation-receipt.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
