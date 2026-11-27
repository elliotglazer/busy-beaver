"""Independent finite native and lexical-binding review of four outer U changes."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import copy,json,hashlib,time
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/q-machine/viable-alternative';START=time.monotonic()
LP='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535';SP='e54ad302713aedd862df1ddcc2e6a34365724cf6b129d495fab1f8bee7e31b1c';TP='1007588ba606cd86aceea3fb5c720af38d7d27a1481d84077001f3dea545db55';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';WP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad';UP='75a117a822fecf5063d569d8852a543e7ec47168a6458a2f68cc5a814a790e5a'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
L=load(M/'native-old-u-four-outer-linked-certificate.json',LP)
parents={'s':load(M/'native-old-u-s-outer-alpha-certificate.json',SP),'t':load(M/'native-old-u-t-outer-alpha-certificate.json',TP),'adapter':load(H/'native-neighborhood-probe-change-certificate.json',PP)}
old=load(H/'native-c2-whole-witness-coordinate-certificate.json',WP);union=load(M/'native-actual-c2-u-union-certificate.json',UP)
reader=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1'
env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);replay=env['ns']['replay']
P=parents['adapter'];parent_report={}
for key,pc in parents.items():
 assert time.monotonic()-START<25
 if key!='adapter':assert pc['templates'][:97]==P['templates'] and pc['terms'][:len(P['terms'])]==P['terms'] and len(pc['templates'])==98
 done,sz,dp,ct=replay(pc);assert not ct.get('CODE_ALIAS_R00',0)
 if key!='adapter':
  sc=pc['templates'][-1];assert not(sc['parameters']or sc['guards']);assert pc['roots']==[sc['name']]
  for a,b in sc['disequalities']:
   x,y=pc['terms'][a],pc['terms'][b];assert x[0]==y[0]=='NUM'and type(x[1])is int and type(y[1])is int and x[1]>=0 and y[1]>=0 and x[1]!=y[1]
  parent_report[key]={'templates':len(done),'rows':len(sc['proof']),'guards':len(sc['disequalities']),'tree_nodes':sz[sc['name']],'tree_depth':dp[sc['name']]}
# All syntax comparisons use a separate local structural pool.
T=[];index={}
def mk(k,*args):
 key=(k,*args)
 if key not in index:assert len(T)<10000;index[key]=len(T);T.append(list(key))
 return index[key]
def import_from(c,i,bindings=None):
 bindings=bindings or {};memo={}
 def go(j):
  if j in bindings:return bindings[j]
  if j in memo:return memo[j]
  x=c['terms'][j]
  if x[0]=='NUM':v=mk(*x)
  else:assert x[0]in('I','R','Q','E');v=mk(x[0],go(x[1]),go(x[2]))
  memo[j]=v;return v
 return go(i)
F=mk('NUM',1);I=lambda a,b:mk('I',a,b)
def imp(i):assert T[i][0]=='I';return T[i][1:]
def both(i):
 n,f=imp(i);assert f==F;a,nb=imp(n);b,f=imp(nb);assert f==F;return a,b
def exists(i,z):
 q,f=imp(i);assert f==F;t=T[q];assert t[0]=='Q'and T[t[1]]==['NUM',z];body,f=imp(t[2]);assert f==F;return body
def allD(i,z):
 t=T[i];assert t[0]=='Q'and T[t[1]]==['NUM',z];return imp(t[2])
@lru_cache(None)
def free(i):
 z=T[i]
 if z[0]=='NUM':assert z[1]==1;return frozenset()
 if z[0]=='I':return free(z[1])|free(z[2])
 if z[0]=='R':return frozenset(T[j][1]for j in z[1:])
 assert z[0]=='Q';return free(z[2])-{T[z[1]][1]}
@lru_cache(None)
def bound_occurrences(i,x):
 z=T[i]
 if z[0]in('NUM','R'):return 0
 if z[0]=='I':return bound_occurrences(z[1],x)+bound_occurrences(z[2],x)
 return int(T[z[1]][1]==x)+bound_occurrences(z[2],x)
shadowed=[]
def lexical_free_change(root,x,y):
 @lru_cache(None)
 def go(i):
  z=T[i]
  if x not in free(i):
   if bound_occurrences(i,y)>0:shadowed.append((x,y,i))
   return i
  if z[0]=='R':return mk('R',*(mk('NUM',y)if T[j][1]==x else j for j in z[1:]))
  if z[0]=='I':return I(go(z[1]),go(z[2]))
  assert z[0]=='Q';q=T[z[1]][1]
  if q==x:return i
  assert q!=y,('actual capture',x,y,i)
  return mk('Q',z[1],go(z[2]))
 return go(root)
def change_unique_binder(root,x,y):
 assert bound_occurrences(root,x)==1
 @lru_cache(None)
 def walk(i):
  z=T[i]
  if z[0]in('NUM','R'):return i
  if z[0]=='I':return I(walk(z[1]),walk(z[2]))
  assert z[0]=='Q'
  if T[z[1]][1]==x:
   assert y not in free(z[2])-{x}
   return mk('Q',mk('NUM',y),lexical_free_change(z[2],x,y))
  return mk('Q',z[1],walk(z[2]))
 return walk(root)
# Extract U from the actual shared witness, not its metadata alone.
sc=next(s for s in old['templates']if s['name']==old['roots'][0]);premise,out=imp(import_from(old,sc['output']));d22,ex23=both(exists(out,22));support=exists(ex23,23);bundle,fg=both(support);d23,tail=both(bundle);well,tail=both(tail);pold,tail=both(tail);U0,tail=both(tail)
assert U0==import_from(old,18676)==import_from(old,old['definitions']['U_row3'])
stages=[U0]
for x,y in ((40,24),(41,25),(42,26),(43,27)):stages.append(change_unique_binder(stages[-1],x,y))
assert shadowed and free(U0)==free(stages[2])==free(stages[4])=={1,22}
Sroot=parents['s']['templates'][-1];Troot=parents['t']['templates'][-1]
assert import_from(parents['s'],Sroot['output'])==I(stages[0],stages[2])
assert import_from(parents['t'],Troot['output'])==I(stages[2],stages[4])
Ds,j=allD(stages[4],24);Cs,j=allD(j,25);Ws,j=imp(j);PS,j=imp(j);Dt,ex27=both(exists(j,26));Ct,j=both(exists(ex27,27));Wt,j=both(j);PT,Un=both(j)
assert PS==lexical_free_change(import_from(old,7436),40,24)
assert PT==lexical_free_change(import_from(old,7457),42,26)
assert Un==import_from(union,union['definitions']['fixed_Union22_24_26'])
urs=next(s for s in union['templates']if s['name']==union['roots'][0]);uin,uout=imp(import_from(union,urs['output']));assert uin==Un
expected={'OldU18676':stages[0],'SAlignedOldU':stages[2],'OuterAlignedOldU':stages[4],'AlignedOldPS':PS,'AlignedOldPT':PT,'AlignedOldUnion':Un,'AlignedOldWellS':Ws,'AlignedOldWellT':Wt}
pins={'s':SP,'t':TP,'adapter':PP};exports={'s':'oldU22ToSAlignedOldU22','t':'sAlignedOldU22ToOuterAlignedOldU22','adapter':'composition'}
def check_link(c):
 assert c['parent_pins']==pins and c['exports']==exports and c['old_witness_sha256']==WP and c['source_union_certificate_sha256']==UP
 assert set(c['definitions'])==set(expected)
 for k,i in c['definitions'].items():assert import_from(c,i)==expected[k]
 proved=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   a=r['parent'];assert a in parents and r['export']==exports[a];pc=parents[a];ps=next(s for s in pc['templates']if s['name']==r['export']);args=[import_from(c,i)for i in r['args']];assert len(args)==len(ps['parameters']) and not ps['guards']
   bd=dict(zip(ps['parameters'],args))
   for u,v in ps['disequalities']:
    uu=T[import_from(pc,u,bd)];vv=T[import_from(pc,v,bd)];assert uu[0]==vv[0]=='NUM'and uu[1]!=vv[1]
   f=import_from(pc,ps['output'],bd)
  else:
   assert r['rule']=='MP';ma,mi=r['args'];assert 0<=ma<j and 0<=mi<j;a,f=imp(proved[ma]);assert a==proved[mi]
  assert f==import_from(c,r['formula']);proved.append(f)
 assert c['endpoint']==4 and len(proved)==5 and proved[4]==import_from(c,c['output'])==I(stages[0],stages[4])
 return True
check_link(L);neg=[]
def reject(label,edit):
 q=copy.deepcopy(L);edit(q)
 try:check_link(q)
 except (AssertionError,KeyError,IndexError,ValueError,TypeError,StopIteration):neg.append(label)
 else:raise AssertionError(label)
reject('wrong S pin',lambda c:c['parent_pins'].__setitem__('s','0'*64))
reject('invented export',lambda c:c['proof'][1].__setitem__('export','P_actual'))
reject('wrong composition middle',lambda c:c['proof'][0]['args'].__setitem__(1,c['definitions']['OldU18676']))
reject('drop first alpha stage',lambda c:c['definitions'].__setitem__('SAlignedOldU',c['definitions']['OldU18676']))
reject('wrong final P S',lambda c:c['definitions'].__setitem__('AlignedOldPS',c['definitions']['AlignedOldPT']))
reject('wrong final P T',lambda c:c['definitions'].__setitem__('AlignedOldPT',c['definitions']['AlignedOldPS']))
reject('wrong union',lambda c:c['definitions'].__setitem__('AlignedOldUnion',c['definitions']['AlignedOldPT']))
reject('wrong witness pin',lambda c:c.__setitem__('old_witness_sha256','0'*64))
reject('wrong union source pin',lambda c:c.__setitem__('source_union_certificate_sha256','0'*64))
reject('assert output without implication',lambda c:c.__setitem__('output',c['definitions']['OuterAlignedOldU']))
reject('future MP',lambda c:c['proof'][2]['args'].__setitem__(1,3))
reject('reverse last MP',lambda c:c['proof'][4]['args'].reverse())
reject('open hypothesis',lambda c:c['proof'][1].__setitem__('rule','HYP'))
for alias,guard in [('s',0),('s',60),('s',118),('t',0),('t',55),('t',109)]:
 pc=copy.deepcopy(parents[alias]);del pc['templates'][-1]['disequalities'][guard]
 try:replay(pc)
 except (AssertionError,KeyError,IndexError,ValueError):neg.append(alias+' omitted guard '+str(guard))
 else:raise AssertionError((alias,guard))
for alias,kind in [('s','GEN'),('t','GEN'),('s','CALL'),('t','MP')]:
 pc=copy.deepcopy(parents[alias]);rows=pc['templates'][-1]['proof'];j,r=next((j,r)for j,r in enumerate(rows)if r['rule']==kind)
 if kind=='GEN':r['args'][1]=j
 elif kind=='CALL':r['args'][0]='unsupported_alpha'
 else:r['args'][0]=j
 try:replay(pc)
 except (AssertionError,KeyError,IndexError,ValueError,StopIteration):neg.append(alias+' wrong '+kind)
 else:raise AssertionError((alias,kind))
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_FOUR_OUTER_U_ALPHA_PASS','linked_sha256':LP,'parents':parent_report,'input_source_U':18676,'stages':[[40,24],[41,25],[42,26],[43,27]],'source_shadow_subtrees_unchanged':len(set(shadowed)),'union_exact_accepted_input':True,'free_labels':[1,22],'negative_controls':neg,'seconds':time.monotonic()-START,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Exact four outer binder changes only; no P normalization, inner member conversion or literal actual-U13199 theorem.'}
out=H/'old-u-four-outer-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
