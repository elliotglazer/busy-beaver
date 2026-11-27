from pathlib import Path
import ast
HERE=Path(__file__).resolve().parent
src=(HERE/'physical_dp.py').read_text(encoding='utf-8-sig')
insert=next(ast.literal_eval(x.value) for x in ast.parse(src).body if isinstance(x,ast.Assign) and any(isinstance(t,ast.Name)and t.id=='insert' for t in x.targets))
context='''
from collections import defaultdict
oldroles=defaultdict(set)
leaf_guard_data=json.loads((HERE.parent/'physical-folds'/'leaf-entry-blocks.json').read_text())
leaf_guards={(r['state'],r['read'],tuple(r['opcode'])):r['sufficient_suffixes'] for r in leaf_guard_data}
for state,ns in e.groups.items():
 for t in ns:oldroles[convert(t)].add(state)
@lru_cache(None)
def compatible(q,p,state):
 if state not in oldroles.get(q,()):return False
 for bit,ch in enumerate(N[q]):
  if leaf(ch):
   guards=leaf_guards.get((state,bit,N[ch]))
   if guards is not None and not any(p.endswith(g) for g in guards):return False
   if state==108 and bit==1:
    required={'CC':'101','CB':'001'}.get(N[ch][0])
    if required is not None and not ('1'+p+'1').endswith(required):return False
  else:
   z,used=edge(state,p,bit)
   if z is None or not compatible(ch,p+str(bit),z):return False
 return True
allowed={q:sum((1<<c) for c in range(8) if any(compatible(q,'1111111111111111'+format(c,'03b'),st)for st in states)) for q,states in oldroles.items()}
@lru_cache(None)
def bad(q,c):
 if leaf(q):return 0
 a,b=N[q];v=bad(a,(2*c)&7)|bad(b,(2*c+1)&7)
 if q in allowed and not (allowed[q]>>c)&1:v|=1<<q
 return v
marker=('CI',999)
marked=sp.apply_closed_splices(e.tree,{(lo,hi):marker})
def locate(t,p=''):
 if t==marker:return p
 if s.leaf(t):return None
 return locate(t[0],p+'0') or locate(t[1],p+'1')
entry_path=locate(marked);entry_context=int(entry_path[-3:],2)
'''
source=(HERE/'nks_dp.py').read_text(encoding='utf-8-sig')
source=source.replace('outside(old)','outside(old)\n'+insert+'\n'+context)
source=source.replace("tokens=e.postfix(e.nks_minus('a','b','c'));n=len(tokens)","tokens=e.postfix(e.nks('a','b','c'));n=len(tokens)")
old="""ranked=sorted(cands.items(),key=lambda x:x[1][:4]);kept=[];counts={}
  for pair,v in ranked:
   lead=v[2]
   if counts.get(lead,0)>=3:continue
   q=v[5]
   if q is None:q=intern(pair)
   if q not in kept:kept.append(q);counts[lead]=counts.get(lead,0)+1
  D[i,j]=kept"""
new="""kept=[]
  def candidate_bad(pair,v,c):
   if v[5] is not None:return bad(v[5],c)
   return bad(pair[0],(2*c)&7)|bad(pair[1],(2*c+1)&7)
  for c in range(8):
   counts={}
   ranked=sorted(cands.items(),key=lambda x:(x[1][0]+3*candidate_bad(x[0],x[1],c).bit_count(),x[1][1],x[1][2]))
   for pair,v in ranked:
    lead=v[2]
    if counts.get(lead,0)>=1:continue
    q=v[5]
    if q is None:q=intern(pair)
    if q not in kept:kept.append(q)
    counts[lead]=counts.get(lead,0)+1
  D[i,j]=kept"""
assert old in source;source=source.replace(old,new)
source=source.replace("'node':q,'internal_cfg", "'node':q,'physical_proxy_cost':(masks[q]&~fixed).bit_count(),'bad_contexts':bad(q,entry_context).bit_count(),'internal_cfg")
source=source.replace("results.sort(key=lambda x:(x['metrics']['dag_nodes'],x['metrics']['maximum_depth']))","results.sort(key=lambda x:(x['physical_proxy_cost']+3*x['bad_contexts'],x['metrics']['dag_nodes'],x['metrics']['maximum_depth']))")
source=source.replace('for row in results[:3]:','for row in results[:6]:').replace('nks-dp-','context-dp-')
source=source.replace('New negative-matrix K schema; macro arithmetic contracts inherited but new schema proof and physical allocation still required.','Unchanged K source; protected-state and three-bit context weighted heuristic. Exact physical allocation still required.')
exec(compile(source,'context_dp','exec'))

