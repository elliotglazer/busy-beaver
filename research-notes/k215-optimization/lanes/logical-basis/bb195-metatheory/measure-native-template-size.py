"""Bounded size analysis of compact native certificates. No proof-tree expansion.

This analyzes text already covered by separate validity reviews. It checks CALL
substitution, scope, dominance witnesses, and freshness, but is not a replacement
for the independent native-rule checker.
"""
from pathlib import Path
from functools import lru_cache
from datetime import datetime, timezone
from collections import Counter
import hashlib, json

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
FILES=[
 ('reviewed76','native-exists-elim-certificate.json','fa7a109b1575b77937553d2f3a84a6f1dcf6ead49aa3792b1da075d6afe04468'),
 ('pending79','native-alpha-assembly-certificate.json','4b782d298be1a0f7c31545a155bb08e2341a0582b693fe04b959c20ed4d20c30')]
OPS={'I','Q','R','E'}
ARITIES={'H1':2,'H2':3,'H3':3,'H4':3,'H5':2,'H6':3,'SYM':2,'GATE':3}
LITERAL=-1

def merge(*profiles):
 out={}
 for p in profiles:
  for k,d in p.items(): out[k]=max(out.get(k,-1),d)
 return out

def compose(profile,actuals):
 out={}
 for k,d in profile.items():
  p={LITERAL:0} if k==LITERAL else actuals[k]
  out=merge(out,{v:d+e for v,e in p.items()})
 return out

def measure(cert):
 terms=cert['terms']; ix={tuple(t):i for i,t in enumerate(terms)}
 assert len(ix)==len(terms)
 profiles=[]; literal_values=set()
 for i,t in enumerate(terms):
  if t[0]=='VAR':
   assert len(t)==3
   profiles.append({i:0})
  elif t[0]=='NUM':
   assert len(t)==2 and type(t[1]) is int and t[1]>=0
   profiles.append({LITERAL:0}); literal_values.add(t[1])
  else:
   assert t[0] in OPS and len(t)==3
   assert all(type(a) is int and 0<=a<i for a in t[1:])
   profiles.append({k:v+1 for k,v in merge(profiles[t[1]],profiles[t[2]]).items()})
 def scoped(t,scope):
  assert type(t) is int and 0<=t<len(terms)
  assert set(profiles[t]) <= scope|{LITERAL}
 def descend(t,path):
  for ch in path:
   assert ch in ('L','R') and terms[t][0]=='I'
   t=terms[t][1 if ch=='L' else 2]
  return t
 def le(u,a,w,guards):
  assert isinstance(w,list)
  if w[0]=='path': assert len(w)==2 and descend(a,w[1])==u
  else:
   assert w[0]=='guard' and len(w)==4 and 0<=w[1]<len(guards)
   v,z=guards[w[1]]
   assert descend(v,w[2])==u and descend(a,w[3])==z
 def neq(a,b,guards):
  return a!=b and any((a==u and b==v) or (a==v and b==u) for u,v in guards)
 @lru_cache(None)
 def sub(t,mapping):
  m=dict(mapping)
  if t in m:return m[t]
  item=terms[t]
  if item[0] in OPS:return ix[(item[0],sub(item[1],mapping),sub(item[2],mapping))]
  return t
 done={}; summaries=[]; rule_counts=Counter(); calls=guards_checked=neq_checked=0
 for s in cert['templates']:
  name=s['name']; assert name not in done
  params=s['parameters']; scope=set(params)
  # Fail closed on structural formals. All current formals are literal VAR slots;
  # structural ACTUALS are supported exactly by profile substitution below.
  assert len(params)==len(scope) and all(terms[p][0]=='VAR' for p in params)
  guards=s['guards']; nes=s.get('disequalities',[])
  for a,b in guards+nes:scoped(a,scope);scoped(b,scope)
  scoped(s['output'],scope)
  allprofile=merge(profiles[s['output']],*(profiles[a] for pair in guards+nes for a in pair))
  depthsources=[]; linear=0; trees=[]; treedepths=[]; rule_counts_local=Counter()
  for j,row in enumerate(s['proof']):
   op=row['rule']; args=row['args']; f=row['formula']; scoped(f,scope)
   rule_counts[op]+=1; rule_counts_local[op]+=1
   p=profiles[f]; numericargs=[]
   if op=='CALL':
    assert len(args)==3
    target,actuals,ws=args; assert target in done
    old,summary=done[target]
    assert len(actuals)==len(old['parameters']) and len(ws)==len(old['guards'])
    for a in actuals:scoped(a,scope)
    mapping=tuple(zip(old['parameters'],actuals))
    assert sub(old['output'],mapping)==f
    for (u,a),w in zip(old['guards'],ws):
     le(sub(u,mapping),sub(a,mapping),w,guards);guards_checked+=1
    for u,a in old.get('disequalities',[]):
     assert neq(sub(u,mapping),sub(a,mapping),nes);neq_checked+=1
    # The variable-specific profile retains correlations between formal slots
    # and structured actual arguments. No max(actual_depth)+max(child_depth).
    p=merge(p,compose(summary['_profile'],{k:profiles[a] for k,a in mapping}))
    numericargs=actuals
    linear+=summary['expanded_linear_rows']
    trees.append(summary['endpoint_tree_nodes']);treedepths.append(summary['endpoint_tree_depth'])
    calls+=1
   elif op=='MP':
    assert len(args)==2 and all(type(a) is int and 0<=a<j for a in args)
    major,minor=args
    assert terms[s['proof'][major]['formula']]==['I',s['proof'][minor]['formula'],f]
    linear+=1;trees.append(1+trees[major]+trees[minor]);treedepths.append(1+max(treedepths[major],treedepths[minor]))
   elif op=='GEN':
    assert len(args)==2; x,prior=args; scoped(x,scope)
    assert type(prior) is int and 0<=prior<j
    assert terms[f]==['Q',x,s['proof'][prior]['formula']]
    numericargs=[x];linear+=1;trees.append(1+trees[prior]);treedepths.append(1+treedepths[prior])
   elif op=='R8':
    assert len(args)==5
    a,b,c,u,w=args
    for v in args[:4]:scoped(v,scope)
    le(u,a,w,guards);guards_checked+=1
    numericargs=args[:4];linear+=1;trees.append(1);treedepths.append(1)
   else:
    assert op in ARITIES and len(args)==ARITIES[op]
    for a in args:scoped(a,scope)
    if op=='GATE':
     x,y,z=args;assert neq(z,x,nes) and neq(z,y,nes);neq_checked+=2
    numericargs=args;linear+=1;trees.append(1);treedepths.append(1)
   p=merge(p,*(profiles[a] for a in numericargs))
   allprofile=merge(allprofile,p)
   depthsources.append(max(p.values(),default=0))
  e=s['endpoint'];assert type(e) is int and 0<=e<len(trees)
  assert s['proof'][e]['formula']==s['output']
  out={'name':name,'compact_rows':len(trees),'expanded_linear_rows':linear,
   'endpoint_tree_nodes':trees[e],'maximum_row_tree_nodes':max(trees),
   'endpoint_tree_depth':treedepths[e],
   'numeric_constructor_depth':max(allprofile.values(),default=0),
   'parameter_depths':[{ 'term_id':k,'name':terms[k][2], 'namespace':terms[k][1], 'depth':allprofile.get(k)} for k in params],
   'literal_constructor_depth':allprofile.get(LITERAL),
   'deepest_compact_rows':[j for j,d in enumerate(depthsources) if d==max(allprofile.values(),default=0)],
   'guard_count':len(guards),'disequality_count':len(nes),'rules':dict(rule_counts_local),
   '_profile':allprofile}
  done[name]=(s,out);summaries.append(out)
 for r in cert['roots']:assert r in done
 out={'template_count':len(summaries),'term_count':len(terms),'call_count':calls,
  'checked_dominance_obligations':guards_checked,'checked_disequality_obligations':neq_checked,
  'formal_policy':'All formals must be VAR; exact profiles support structural CALL actuals.',
  'literal_values':sorted(literal_values),'literal_maximum_bit_length':max(max(1,x.bit_length()) for x in literal_values),
  'padded_c0':4,'root_names':cert['roots'],'rules':dict(rule_counts),
  'max_expanded_linear_rows':max(s['expanded_linear_rows'] for s in summaries),
  'max_endpoint_tree_nodes':max(s['endpoint_tree_nodes'] for s in summaries),
  'max_intermediate_tree_nodes':max(s['maximum_row_tree_nodes'] for s in summaries),
  'max_numeric_constructor_depth':max(s['numeric_constructor_depth'] for s in summaries),
  'templates':summaries}
 out['safe_subset_C']=max(2,out['max_expanded_linear_rows'],out['max_intermediate_tree_nodes'])
 out['safe_subset_d']=max(1,out['max_numeric_constructor_depth'])
 for s in summaries:del s['_profile']
 return out

def synthetic_profile_checks():
 # Independent explicit small symbolic trees: substitution before depth compared
 # to the max-plus profiles. Includes two differently deep slots and literals.
 import random
 rng=random.Random(195)
 def randtree(n):
  if not n or rng.randrange(3)==0:return rng.choice(['a','b',0])
  return ('I',randtree(n-1),randtree(n-1))
 def profile(t):
  if not isinstance(t,tuple):return {t:0}
  return {k:d+1 for k,d in merge(profile(t[1]),profile(t[2])).items()}
 def substitute(t,m):
  if not isinstance(t,tuple):return m.get(t,t)
  return (t[0],substitute(t[1],m),substitute(t[2],m))
 def comp(p,m):
  o={}
  for k,d in p.items():o=merge(o,{x:d+e for x,e in profile(m.get(k,k)).items()})
  return o
 for _ in range(500):
  t=randtree(4);m={'a':randtree(3),'b':randtree(2)}
  assert comp(profile(t),m)==profile(substitute(t,m))
 return 500

def main():
 results=[]
 for label,filename,pin in FILES:
  p=ROOT/'lanes/k-schema/viable-alternative'/filename;raw=p.read_bytes()
  assert hashlib.sha256(raw).hexdigest()==pin
  result=measure(json.loads(raw))
  result.update(label=label,certificate=str(p.relative_to(ROOT)).replace('\\','/'),certificate_sha256=pin)
  results.append(result)
 report={'utc':datetime.now(timezone.utc).isoformat(),
  'analyzer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
  'status':'BOUNDED_FIXED_LIBRARY_SIZE_MEASUREMENT',
  'synthetic_exact_composition_cases':synthetic_profile_checks(),
  'scope':'Size and CALL/guard structure only; not full primitive-rule validity, whole compiler constants, arithmetic internalization, or a kernel theorem.',
  'libraries':results}
 raw=(json.dumps(report,indent=2)+'\n').encode()
 assert len(raw)<1024*1024
 p=HERE/'native-template-size-measurement.json'
 assert not p.exists(),'Refusing to overwrite a receipt'
 p.write_bytes(raw)
 print(json.dumps({'output':str(p),'output_bytes':len(raw),'output_sha256':hashlib.sha256(raw).hexdigest(),
  'libraries':[{k:r[k] for k in ('label','template_count','safe_subset_C','safe_subset_d','padded_c0','max_expanded_linear_rows','max_endpoint_tree_nodes','checked_dominance_obligations','checked_disequality_obligations')} for r in results]},indent=2))

if __name__=='__main__':main()