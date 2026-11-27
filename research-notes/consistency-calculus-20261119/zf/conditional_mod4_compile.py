"""Price the residue observer with the conditional-top source.

The exact source modulus test uses CC4. Its specialized control action
erases the five known remaining local address bits, then returns through
the old decoder. No guard state is assumed globally exclusive.
"""
from pathlib import Path
import json,hashlib
R=Path(__file__).resolve().parent
n={'__file__':str(R/'conditional_shift_compile.py')}
exec(compile((R/'conditional_shift_compile.py').read_text().split('variants=[]')[0],'setup','exec'),n)
s=n['s'];D=n['D'];C=n['C'];B=n['B']
stem0='conditional-shift-cache-before-clear-212'
rec=json.loads((R/(stem0+'-receipt.json')).read_text());inv={v:int(k)for k,v in rec['native_to_dense'].items()}
T={(inv[int(q)],int(b)):(int(w),1 if d=='R'else -1,inv[int(t)])for q,b,w,d,t in(l.split()for l in(R/(stem0+'.tm')).read_text().splitlines())}
old=s.tree(json.loads((R/(stem0+'.sites.json')).read_text()))
guard=s.tree(json.loads((R/'conditional-mod4-shapes.json').read_text())['survivors'][0]['rows'])
assert s.boundary(guard)==(0,0,True)
tree=((guard,s.subtree(old,'01')),(s.subtree(old,'10'),C(2)))
rows=s.sites(tree);assert s.graph_intervals(rows)==s.graph_arithmetic(rows)[0]
fresh=[];reverse={(T[q,0],T[q,1]):q for q,b in T if b==0}
def state(arcs):
 if arcs in reverse:return reverse[arcs]
 q=max([209,*[z for z,b in T]])+1;fresh.append(q);T[q,0],T[q,1]=arcs;reverse[arcs]=q;return q
# The CC4 leaf is at00101011. Erase the remaining10101, right to left.
control_target=2
for bit in map(int,'10101'):
 candidates=[q for q,b in T if b==bit and T[q,b]==(0,-1,control_target)]
 control_target=min(candidates)if candidates else state(((0,-1,control_target),(0,-1,control_target)))
cc4=control_target
cc3_fixed=state(((0,-1,15),(0,-1,15)))
def branch(node,bit,p):
 if s.leaf(node):
  if node==C(4):return(0,-1,cc4)
  if node==C(3):return(0,-1,cc3_fixed)
  if node==B(1):return(0,-1,127)
  if node==('CH',None):return(0,1,209)
  assert node==D(5)
  return(bit,1,43 if p.endswith('00') else 210)
 return(bit,1,assemble(node,p))
def assemble(node,p):
 return state(tuple(branch(node[b],b,p+str(b))for b in(0,1)))
entry=assemble(guard,'00')
root_left=state(((0,1,entry),T[49,1]))
T[74,0]=(0,1,root_left);T[128,1]=(0,-1,15)
seen=set();todo=[0]
while todo:
 q=todo.pop()
 if q==209 or q in seen:continue
 seen.add(q);todo.extend(T[q,b][2]for b in(0,1))
names={q:i for i,q in enumerate(sorted(seen))};names[209]=len(seen)
stem='conditional-shift-mod4-sixzero-'+str(len(seen));tp=R/(stem+'.tm');sp=R/(stem+'.sites.json')
tp.write_text(''.join(f'{names[q]} {b} {w} {"R"if d==1 else"L"} {names[t]}\n'for(q,b),(w,d,t)in sorted(T.items())if q in seen));sp.write_bytes(s.compact(rows))
out={**rec,'stem':stem,'status':'MOD4_SOURCE_LITERAL_UNVERIFIED','native_to_dense':names,'working_states':len(seen),'source_metrics':s.metrics(tree),'new_native_states':fresh,'control4_entry':cc4,'source_guard':s.sites(guard),'table_sha256':hashlib.sha256(tp.read_bytes()).hexdigest(),'source_sha256':hashlib.sha256(sp.read_bytes()).hexdigest(),'guard_protocol':'Observes original cache H mod4=1; conditional tail preserves H, and global scratch increment is removed.'}
(R/(stem+'-receipt.json')).write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items()if k!='native_to_dense'},indent=2))
