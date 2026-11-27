"""Bounded shared-source assembly of conditional-top Shift alternatives.

Start with return-deleted206. Keep the old tail decoder for its interior
arithmetic callers; change only its external source edge129/1. Source-level
finite calibration precedes literal pricing. No startup claim is implied.
"""
from pathlib import Path
from functools import lru_cache
import json,hashlib
R=Path(__file__).resolve().parent
ns={'__file__':str(R/'source_rotations.py')}
exec(compile((R/'source_rotations.py').read_text().split('parents=defaultdict(list)')[0],'setup','exec'),ns)
s,oldtree,oldbase,groups=[ns[x]for x in('s','tree','base','groups')]
base={k:(w,d,83 if t==17 else t)for k,(w,d,t)in oldbase.items()if k[0]!=17}
source=json.loads((R/'mp-fallthrough206.sites.json').read_text());source_tree=s.tree(source)
I=lambda r:('CI',r)
D=lambda r:('CD',r)
C=lambda k:('CC',k)
B=lambda k:('CB',k)
def seq(*xs):
 assert xs
 out=xs[-1]
 for n in reversed(xs[:-1]):out=(n,out)
 return out
def move(a,b):return(D(a),(I(b),C(2)))
def splitmove(a,b,c):return(D(a),(I(b),(I(c),C(3))))
oldtail=s.subtree(oldtree,'1011')
copyH=s.subtree(oldtree,'10111')
clearT=move(1,6)
assert oldtail==(clearT,copyH)
variants=[]
for order in[(1,5),(5,1)]:
 zero_restore=splitmove(6,*order)
 # ClearT first. Positive branch consumes one H, compensates T and S,
 # uses the old copying tail, and skips the zero-only restoration.
 for compensation in[(I(1),I(6)),(I(6),I(1))]:
  positive=seq(*compensation,copyH,B(1))
  tail=(clearT,((D(5),positive),zero_restore))
  variants.append(('after-clear-'+''.join(map(str,order))+'-'+str(compensation[0][1]),tail))
for order in[(5,6),(6,5)]:
 copyT=(splitmove(1,*order),move(6,1))
 positive=seq(I(5),oldtail,B(1))
 tail=((D(5),positive),copyT)
 variants.append(('before-clear-'+''.join(map(str,order)),tail))
def calibrate(tail):
 rs=s.sites((tail,('CH',None)));g=s.graph_intervals(rs);finish=len(rs)-1
 assert s.boundary(tail)==(0,0,False)
 for t in range(9):
  for h in range(9):
   regs=[2,t,3,4,5,h,0,0,8];pc=0
   for tick in range(10000):
    if pc==finish:break
    _,op,a=rs[pc];out=g[pc][1]
    if op=='CI':regs[a]+=1;pc=out[0]
    elif op=='CD':
     zero=regs[a]==0
     if not zero:regs[a]-=1
     pc=out[0 if zero else 1]
    else:assert op in('CB','CC');pc=out[0]
   else:raise ValueError('calibration fuel')
   assert regs==[2,t if h==0 else h,3,4,5,t+h,0,0,8],(t,h,regs)
 return 81
donors={}
for q,vs in groups.items():
 if (q,0)not in base or q in {17,11,74,125,128,129}:continue
 for node in vs:
  if len(s.sites(node))<=30:donors.setdefault(node,q)
# Existing leaf selectors already encode physical register positions.
selectors={0:21,1:24,2:48,3:31,4:46,5:51,6:56,7:32,8:35}
control={('CC',2):(0,-1,15),('CC',3):(0,-1,94),('CB',1):(0,-1,127)}
reports=[]
for ident,tail in variants:
 cases=calibrate(tail);newtree=s.replace(source_tree,'1011',tail);rows=s.sites(newtree)
 assert s.graph_intervals(rows)==s.graph_arithmetic(rows)[0]
 T=dict(base);reverse={(T[q,0],T[q,1]):q for q,b in T if b==0};fresh=[];used_donors=set()
 def state(arcs):
  if arcs in reverse:return reverse[arcs]
  q=210+len(fresh);fresh.append(q);T[q,0],T[q,1]=arcs;reverse[arcs]=q;return q
 def branch(n,bit):
  if s.leaf(n)and n in control:
   assert bit==1
   return control[n]
  return(bit,1,assemble(n))
 @lru_cache(None)
 def assemble(n):
  if n in donors:
   used_donors.add(donors[n]);return donors[n]
  if s.leaf(n):
   op,a=n;assert op in('CI','CD')
   return state(((0,1,47 if op=='CI'else 23),(0,1,selectors[a])))
  return state((branch(n[0],0),branch(n[1],1)))
 entry=assemble(tail);T[129,1]=(1,1,entry)
 seen=set();todo=[0]
 while todo:
  q=todo.pop()
  if q==209 or q in seen:continue
  seen.add(q);todo.extend(T[q,b][2]for b in(0,1))
 states=sorted(seen);names={q:i for i,q in enumerate(states)};names[209]=len(states)
 stem='conditional-shift-'+ident+'-'+str(len(states))
 tp=R/(stem+'.tm');sp=R/(stem+'.sites.json')
 tp.write_text(''.join(f'{names[q]} {b} {w} {"R"if d==1 else"L"} {names[t]}\n'for(q,b),(w,d,t)in sorted(T.items())if q in seen));sp.write_bytes(s.compact(rows))
 record={'id':ident,'stem':stem,'status':'SOURCE_CALIBRATED_LITERAL_UNVERIFIED','working_states':len(states),'native_to_dense':names,'new_states':fresh,'entry_native':entry,'donor_states':sorted(used_donors),'source_metrics':s.metrics(newtree),'tail_instructions':len(s.sites(tail)),'finite_tail_cases':cases,'table_sha256':hashlib.sha256(tp.read_bytes()).hexdigest(),'source_sha256':hashlib.sha256(sp.read_bytes()).hexdigest(),'guard_protocol':'Tail leaves H=t+h and scratch6=0; unchanged CI6 and guard test sum=1.','full_runtime':'pending','blank_startup':'pending'}
 (R/(stem+'-receipt.json')).write_text(json.dumps(record,indent=2)+'\n')
 reports.append({k:v for k,v in record.items()if k!='native_to_dense'})
out={'status':'BOUNDED_SHARED_DONOR_PRICE','variants':reports,'minimum_states':min(x['working_states']for x in reports)}
(R/'conditional-shift-intake.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
