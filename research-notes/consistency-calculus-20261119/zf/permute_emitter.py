"""Exact symbolic macro intake and bounded head-row donor reassembly.
Output tables are synthesis candidates, not accepted machines.
"""
from pathlib import Path
from functools import lru_cache
from collections import defaultdict,Counter
import json,re,random,time,itertools,hashlib,sys
R=Path(__file__).resolve().parent;REF=R.parent/'review/zf-emitter-reference'
ns={'__file__':str(R/'source_rotations.py')}
exec(compile((R/'source_rotations.py').read_text().split('parents=defaultdict(list)')[0],'setup','exec'),ns)
base,groups,tree,s=ns['base'],ns['groups'],ns['tree'],ns['s']
import source_splice as sp
ops=re.search(r'def program : List Op := \[(.*?)\]',(REF/'AXArithmetic.lean').read_text(),re.S)[1]
ops=re.findall(r'\.(\w+)',ops)
bind={}
for path in REF.glob('ModelNativeAXBindings*.lean'):
 for k,op,a,b in re.findall(r'theorem op_(\d+) : Realizes \(M:=M\) \.(\w+) (\d+) (\d+)',path.read_text(encoding='utf-8')):bind[int(k)]=(op,int(a),int(b))
assert len(ops)==len(bind)==305
for i,op in enumerate(ops):assert bind[i][0]==op
for i in range(304):assert bind[i][2]==bind[i+1][1]
primitive_rows=s.sites(tree);macro_words={};macro_occurrences=Counter()
for i,op in enumerate(ops):
 _,a,b=bind[i];w=tuple(tuple(r[1:])for r in primitive_rows[a:b])
 if op in macro_words:assert macro_words[op]==w,(i,op,a,b)
 else:macro_words[op]=w
 macro_occurrences[op]+=1
Z=('zero',);atoms=[('atom',i)for i in range(6)]
def plus(a,b):return b if a==Z else a if b==Z else ('add',a,b)
def run(code):
 t,a,d,h=atoms[:4];fields=list(atoms[4:]);stack=[];trace=[]
 for i,op in enumerate(code):
  trace.append((i,t,tuple(stack)))
  if op=='push':stack.insert(0,t);t=Z
  elif op=='cons':t=('im',stack.pop(0),t)
  elif op=='copyA':t=plus(t,a)
  elif op=='copyD':t=plus(t,d)
  elif op=='copyH':t=plus(t,h)
  elif op=='incT':t=('succ',t)
  elif op=='readH':h=plus(h,fields.pop(0))
  elif op=='readD':d=plus(d,fields.pop(0))
 return (t,a,d,h,tuple(fields),tuple(stack)),trace
result,trace=run(ops);finalstack=result[-1]
boundaries=[i for i,t,stack in trace if ops[i]=='push'and t in finalstack and stack==tuple(finalstack[finalstack.index(t)+1:])]
assert len(boundaries)==9,(boundaries,finalstack)
# GEN and rho8 occupy the first two blocks; six logical heads follow.
starts=boundaries;headranges=[(starts[j],starts[j+1])for j in range(2,8)]
assert starts[:3]==[0,8,29]
lo,hi=bind[starts[2]][1],bind[starts[8]][1]
word=s.sites(tree)
def forest(lo,hi):
 return sp.closed_forest(tree,lo,hi)
headtrees=[sp.serial(forest(bind[a][1],bind[b][1]))for a,b in headranges]
headops=[ops[a:b]for a,b in headranges]
for permutation in itertools.permutations(range(6)):
 newops=ops[:starts[2]]+sum((headops[i]for i in permutation),[])+ops[starts[8]:]
 newresult,_=run(newops)
 assert newresult[:-1]==result[:-1]
 assert Counter(newresult[-1])==Counter(result[-1])
intake={'macro_count':len(ops),'all_macro_occurrences_match_exact_primitive_words':True,'macro_word_lengths':{k:len(v)for k,v in macro_words.items()},'macro_occurrences':dict(macro_occurrences),'output_push_indices':starts,'head_macro_ranges':headranges,'head_source_ranges':[(bind[a][1],bind[b][1])for a,b in headranges],'replacement_source_interval':[lo,hi],'all_720_permutations_preserve_symbolic_output_multiset':True,'retained_top_and_parameters_and_fields':True}
(R/'head-permutation-intake.json').write_text(json.dumps(intake,indent=2)+'\n');print(json.dumps(intake),flush=True)
@lru_cache(None)
def sh(n):
 if s.leaf(n):return 0,0,0
 a,b=sh(n[0]),sh(n[1]);return a[0]+1,max(a[0]+1,a[1],b[1]),max(a[2],b[2])+1
oldstates=defaultdict(set)
for q,gs in groups.items():
 for n in gs:oldstates[n].add(q)
pure={q for q,b in base if b==0 and all(base[q,b][:2]==(b,1)for b in(0,1))}
leafacts=defaultdict(Counter)
for q,gs in groups.items():
 for n in gs:
  for b in(0,1):
   if s.leaf(n[b]):leafacts[n[b],b][base[q,b]]+=1
def compile_tree(new):
 target=175;prefix='10101001010';new=s.subtree(new,prefix)
 T=dict(base);rev={(base[q,0],base[q,1]):q for q,b in base if b==0 and q!=target};fresh=500
 @lru_cache(None)
 def go(n):
  nonlocal fresh
  if n in oldstates:return min(oldstates[n])
  assert not s.leaf(n),n
  edges=tuple(leafacts[ch,b].most_common(1)[0][0]if s.leaf(ch)else(b,1,go(ch))for b,ch in enumerate(n))
  if edges in rev:return rev[edges]
  q=fresh;fresh+=1;rev[edges]=q;T[q,0],T[q,1]=edges;return q
 # Only the enclosing emitter subtree is replaced. Ancestors remain exact.
 assert not s.leaf(new)
 for b,ch in enumerate(new):T[target,b]=leafacts[ch,b].most_common(1)[0][0]if s.leaf(ch)else(b,1,go(ch))
 seen=set();agenda=[0]
 while agenda:
  q=agenda.pop()
  if q==209 or q in seen:continue
  seen.add(q);agenda.extend(T[q,b][2]for b in(0,1))
 return {k:v for k,v in T.items()if k[0]in seen}
def join(seq,rng):
 seq=list(seq);known=set(oldstates)
 while len(seq)>1:
  freq=Counter(zip(seq,seq[1:]));opts=[]
  for pair,n in freq.items():
   shape=sh(pair)
   if shape[1]>7 or shape[2]>44:continue
   opts.append(((int(pair in known)*2+n-1,-shape[2],rng.random()),pair))
  if not opts:return None
  pair=max(opts,key=lambda x:x[0])[1];known.add(pair);out=[];i=0
  while i<len(seq):
   if i+1<len(seq)and(seq[i],seq[i+1])==pair:out.append(pair);i+=2
   else:out.append(seq[i]);i+=1
  seq=out
 return seq[0]
@lru_cache(None)
def flat(n):return (n,)if s.leaf(n)else flat(n[0])+flat(n[1])
patterns=defaultdict(list)
for n in oldstates:
 if s.boundary(n)==(0,0,False):patterns[flat(n)[0]].append((flat(n),n))
patterns[('CI',1)].append(((('CI',1),),('CI',1)))
for p in patterns.values():p.sort(key=lambda x:-len(x[0]))
def segment(word):
 count=len(word);cost=[10**9]*(count+1);choice=[None]*count;cost[count]=0
 for i in range(count-1,-1,-1):
  for pat,n in patterns[word[i]]:
   end=i+len(pat)
   if end<=count and word[i:end]==pat and cost[end]+1<cost[i]:cost[i]=cost[end]+1;choice[i]=(end,n)
 if choice[0]is None:return None
 out=[];i=0
 while i<count:
  i,n=choice[i];out.append(n)
 return out
randomgen=random.Random(206);perms=list(itertools.permutations(range(6)));randomgen.shuffle(perms);began=time.monotonic();records=[];found=[];best=1000
for permutation in perms:
 # Preserve old head bodies; the glue between six closed blocks is reassembled.
 for rep in range(3):
  atoms=segment(sum((flat(headtrees[i])for i in permutation),()))
  if atoms is None:continue
  replacement=join(atoms,randomgen)
  if replacement is None:continue
  new=sp.apply_closed_splices(tree,{(lo,hi):replacement});T=compile_tree(new);count=len(T)//2
  rec={'order':permutation,'rep':rep,'states':count};records.append(rec)
  if count<best:best=count;print(json.dumps({'best':rec}),flush=True)
  if count<=206:
   newrows=s.sites(new);assert s.graph_arithmetic(newrows)[0]==s.graph_intervals(newrows)
   names={q:i for i,q in enumerate(sorted({q for q,b in T}))};names[209]=len(names);ident=f'permuted-{len(found)}';tp=R/(ident+'.tm');fp=R/(ident+'.sites.json')
   tp.write_text(''.join(f'{names[q]} {b} {w} {"R"if d==1 else"L"} {names[t]}\n'for(q,b),(w,d,t)in sorted(T.items())));fp.write_bytes(s.compact(newrows))
   found.append(dict(rec,id=ident,native_to_dense=names,table_sha256=hashlib.sha256(tp.read_bytes()).hexdigest(),source_sha256=hashlib.sha256(fp.read_bytes()).hexdigest()))
   if len(found)>=3:break
  if time.monotonic()-began>100:break
 if len(found)>=3 or time.monotonic()-began>100:break
report={'scope':'Symbolic macro permutation valid; source/literal compiler acceptance pending','trials':len(records),'seconds':time.monotonic()-began,'best_states':best,'found':found,'records':records}
(R/'head-permutation-receipt.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items()if k!='records'}))
