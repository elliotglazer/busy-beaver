"""Small independent diagnostics for retained-syntax bounded query recipes."""
from pathlib import Path
from collections import Counter
from datetime import datetime,timezone
import ast,hashlib,json,copy
HERE=Path(__file__).resolve().parent
ns={'Counter':Counter}
src=ast.parse((HERE/'check_positive_parse_retained_ast.py').read_text())
exec(compile(ast.Module(body=[f for f in src.body if isinstance(f,ast.FunctionDef)],type_ignores=[]),'<own retained syntax helpers>','exec'),ns)
encode,records,consume=(ns[k]for k in ('encode','records','consume'))

def ancestors(rows):
 s=len(rows);a=[[False]*s for _ in rows]
 for j in reversed(range(s-1)):
  p=rows[j][6];assert p>j
  for k in range(s):a[j][k]=(k==p or a[p][k])
 return a

def as_tree(rows,i):
 r=rows[i];tag,_,u,v,l,q,_,_=r
 if tag==0:return ('F',)
 if tag==1:return ('R',u,v)
 if tag==3:return ('I',as_tree(rows,l),as_tree(rows,q))
 assert tag==4;return ('Q',u,as_tree(rows,l))

def support(a):
 if a[0]=='F':return set()
 if a[0]=='R':return {a[1],a[2]}
 if a[0]=='I':return support(a[1])|support(a[2])
 return support(a[2])-{a[1]}

def labs(a):
 if a[0]=='F':return set()
 if a[0]=='R':return {a[1],a[2]}
 if a[0]=='I':return labs(a[1])|labs(a[2])
 return labs(a[2])|{a[1]}

def query(rows,anc,i,v):
 s=len(rows);desc=lambda j:j==i or anc[j][i]
 all_near=[];trace=[]
 for j in range(s):
  near=s;trace.append((j,0,near,0,0,0))
  for k in range(s):
   matched=anc[j][k]and desc(k)and rows[k][0]==4 and rows[k][2]==v
   if near==s and matched:near=k
   trace.append((j,k+1,near,0,0,0))
   matches=[h for h in range(k+1)if anc[j][h]and desc(h)and rows[h][0]==4 and rows[h][2]==v]
   assert near==(min(matches)if matches else s)
  all_near.append(near)
 free=False;occ=s;slot=0;outer=[(0,free,occ,slot,0,0)]
 lab=False
 for j,r in enumerate(rows):
  if desc(j)and r[0]in(1,4):
   lab=lab or r[2]==v or(r[0]==1 and r[3]==v)
  if not free and desc(j)and r[0]==1 and all_near[j]==s and v in r[2:4]:
   free=True;occ=j;slot=0 if r[2]==v else 1
  outer.append((j+1,free,occ,slot,0,0))
 return free,lab,trace+outer

def maxquery(rows,anc,i):
 s=len(rows);mx=0;occ=s;slot=0;trace=[(0,mx,occ,slot,0,0)]
 for j,r in enumerate(rows):
  candidate=0;which=0
  if j==i or anc[j][i]:
   if r[0]==1:candidate=max(r[2],r[3]);which=0 if r[2]>=r[3]else 1
   elif r[0]==4:candidate=r[2];which=2
  if candidate>mx:mx=candidate;occ=j;slot=which
  trace.append((j+1,mx,occ,slot,0,0))
 return mx,trace

def compact(rows,anc,i):
 s=len(rows);rank=[0];selected=[]
 for j in range(s):
  hit=(j==i or anc[j][i]);selected.append(hit);rank.append(rank[-1]+hit)
 out=[];n=rank[-1]
 for j,r in enumerate(rows):
  if not selected[j]:continue
  q=r.copy();tag=r[0]
  if tag in(3,4):q[4]=rank[r[4]]
  if tag==3:q[5]=rank[r[5]]
  q[6]=n if j==i else rank[r[6]]
  out.append(q)
 return out

asts=[('F',),('R',1,1),('Q',2,('R',1,2)),
 ('I',('R',1,1),('Q',1,('R',1,2))),
 ('I',('F',),('Q',2,('R',2,1))),
 ('Q',1,('I',('R',1,2),('Q',2,('R',2,1)))),
 ('Q',1,('Q',1,('R',1,2))),
 ('I',('F',),('I',('F',),('F',)))]
queries=0;subtrees=0;trace_rows=0
for tree in asts:
 original=records(tree)
 for mutable in (False,True):
  rows=copy.deepcopy(original)
  if mutable:
   for j,r in enumerate(rows):
    if r[0]in(1,4):r[2]=1+(r[2]+j)%5
    if r[0]==1:r[3]=1+(r[3]+j)%5
  anc=ancestors(rows)
  for i in range(len(rows)):
   a=as_tree(rows,i);mx,tr=maxquery(rows,anc,i)
   assert mx==max(labs(a),default=0);trace_rows+=len(tr)
   extracted=compact(rows,anc,i)
   assert as_tree(extracted,len(extracted)-1)==a
   if not mutable:
    assert consume(rows[i][1],8,extracted)==a
    assert len(extracted)<=rows[i][1].bit_length()
   subtrees+=1
   for v in range(1,7):
    free,lab,tr=query(rows,anc,i,v)
    assert free==(v in support(a))and lab==(v in labs(a))
    queries+=1;trace_rows+=len(tr)
# A binder outside the selected subtree must not bind the query's occurrence.
r=records(('Q',1,('R',1,2)));a=ancestors(r)
assert query(r,a,0,1)[0]and not query(r,a,1,1)[0]
result={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_RETAINED_SYNTAX_QUERIES_PASS',
 'note_sha256':hashlib.sha256((HERE/'bounded-retained-syntax-queries.txt').read_bytes()).hexdigest(),
 'query_instances':queries,'subtree_instances':subtrees,'constructed_six_field_trace_rows':trace_rows,
 'mutable_labels_tested':True,'scope':'Small standard-model check of exact scan witnesses, current-label FV/max meanings, and tag-preserving subtree extraction. No arithmetic kernel proof.'}
(HERE/'bounded-retained-syntax-queries-check.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result))

