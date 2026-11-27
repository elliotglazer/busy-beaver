"""Small diagnostic for exact fixed-shape capture-safe substitution history."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import json,hashlib
HERE=Path(__file__).resolve().parent
@lru_cache(None)
def labs(a):
 if a[0]=='F':return frozenset()
 if a[0]=='R':return frozenset(a[1:])
 if a[0]=='I':return labs(a[1])|labs(a[2])
 return labs(a[2])|{a[1]}
@lru_cache(None)
def fv(a):
 if a[0]=='F':return frozenset()
 if a[0]=='R':return frozenset(a[1:])
 if a[0]=='I':return fv(a[1])|fv(a[2])
 return fv(a[2])-{a[1]}
@lru_cache(None)
def reference(a,x,y):
 if x==y or a[0]=='F':return a
 if a[0]=='R':return ('R',*(y if z==x else z for z in a[1:]))
 if a[0]=='I':return ('I',reference(a[1],x,y),reference(a[2],x,y))
 z,b=a[1:]
 if z==x or x not in fv(b):return a
 if z!=y:return ('Q',z,reference(b,x,y))
 w=1+max({x,y}|set(labs(b)))
 return ('Q',w,reference(reference(b,y,w),x,y))
def table(a):
 rows=[]
 def go(a):
  k=a[0]
  if k in ('F','R'):left=right=0
  elif k=='I':left,right=go(a[1]),go(a[2])
  else:left,right=go(a[2]),0
  i=len(rows);u=a[1]if k in ('R','Q')else 0;v=a[2]if k=='R'else 0
  rows.append({'k':k,'u':u,'v':v,'l':left,'r':right,'p':None})
  for child in ([left,right]if k=='I'else[left]if k=='Q'else[]):rows[child]['p']=i
  return i
 root=go(a);rows[root]['p']=len(rows)
 return rows

def run(a,x,y):
 rows=table(a);s=len(rows);anc=[[False]*s for _ in range(s)]
 for i in reversed(range(s)):
  p=rows[i]['p']
  if p<s:anc[i]=[j==p or anc[p][j]for j in range(s)]
 desc=lambda root,j:j==root or anc[j][root]
 labels=[[r['u'],r['v']]for r in rows];active=[False]*s;active[-1]=True
 def free_at(root,j,slot,v,lab):
  return desc(root,j)and rows[j]['k']=='R'and lab[j][slot]==v and not any(anc[j][k]and desc(root,k)and rows[k]['k']=='Q'and lab[k][0]==v for k in range(s))
 def free(root,v,lab):return any(free_at(root,j,q,v,lab)for j in range(s)for q in [0,1])
 def maximum(root,lab):return max([0]+[lab[j][q]for j in range(s)if desc(root,j)for q in ([0,1]if rows[j]['k']=='R'else[0]if rows[j]['k']=='Q'else[])])
 history=[{'labels':[z[:]for z in labels],'active':active[:]}];captures=[];branches={}
 for i in reversed(range(s)):
  old=[z[:]for z in labels];kind='inactive';w=0
  if active[i]:
   active[i]=False;r=rows[i];k=r['k']
   if x==y:kind='same'
   elif k=='F':kind='false'
   elif k=='R':kind='atom';labels[i]=[y if z==x else z for z in old[i]]
   elif k=='I':kind='implication';active[r['l']]=active[r['r']]=True
   elif old[i][0]==x:kind='shadow'
   elif not free(r['l'],x,old):kind='vacuous'
   elif old[i][0]!=y:kind='safe';active[r['l']]=True
   else:
    kind='capture';body=r['l'];w=1+max(x,y,maximum(body,old));labels[i][0]=w
    for j in range(s):
     for q in [0,1]:
      if free_at(body,j,q,y,old):labels[j][q]=w
    active[body]=True;captures.append((i,w))
  branches[kind]=branches.get(kind,0)+1
  history.append({'i':i,'kind':kind,'w':w,'labels':[z[:]for z in labels],'active':active[:]})
 out=[]
 for i,r in enumerate(rows):
  k=r['k']
  out.append(('F',)if k=='F'else('R',*labels[i])if k=='R'else('I',out[r['l']],out[r['r']])if k=='I'else('Q',labels[i][0],out[r['l']]))
 assert not any(active)
 expected=reference(a,x,y);assert out[-1]==expected
 assert fv(out[-1])==(fv(a)-{x})|({y}if x in fv(a)else set())
 assert len(table(out[-1]))==s
 assert max([x,y]+[v for pair in labels for v in pair])<=max({x,y}|set(labs(a)))+len(captures)
 assert len(history)==s+1
 return {'input':a,'x':x,'y':y,'output':out[-1],'nodes':s,'captures':captures,'branches':branches,'history':history}
fixtures=[
 (('F',),1,2),(('R',1,1),1,2),(('R',1,2),1,1),
 (('Q',1,('R',1,2)),1,2),(('Q',2,('R',3,2)),1,2),
 (('Q',3,('R',1,2)),1,2),(('Q',2,('R',1,2)),1,2),
 (('Q',2,('Q',2,('R',1,2))),1,2),
 (('Q',2,('I',('R',1,2),('Q',2,('R',1,2)))),1,2),
 (('Q',2,('I',('R',1,2),('Q',4,('R',1,2)))),1,2),
 (('I',('Q',2,('R',1,2)),('Q',2,('R',1,2))),1,2)]
results=[run(*a)for a in fixtures]
# Actual policy can reuse3 in nested scopes; a global counter would differ.
assert results[7]['output']==('Q',3,('Q',3,('R',2,3)))
assert results[9]['captures'][0][1]==5
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_EXACT_SUBSTITUTION_HISTORY_PASS','fixtures':len(results),
 'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'results':results,
 'scope':'Small diagnostic of fixed-shape macro histories against exact recursive S; no internal arithmetic or kernel theorem.'}
(HERE/'capture-substitution-history-check.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps({k:v for k,v in r.items()if k!='results'}))
