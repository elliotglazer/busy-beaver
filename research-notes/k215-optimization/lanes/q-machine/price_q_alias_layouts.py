"""Bounded source pricing of coherent aliases, translated from Q283.
Only source layouts strictly smaller than accepted Q280 are emitted.
"""
from pathlib import Path
from math import isqrt
import hashlib,json,sys,time
import q_merged_predecessor as base
import word_dp
P=Path(__file__).parent;q=base.q;s=base.s;d=base.d;sp=base.sp
sys.path.insert(0,str(P.parent/'formula-encoding/pa196-backend'))
import baseline as pa

def unpair(n):
 w=(isqrt(8*n+1)-1)//2;y=n-w*(w+1)//2
 return w-y,y

def term(code):
 if code==0 or code%2:return str(code)
 x,y=unpair(code//2);return q.A(term(x),term(y))

def map_ast(f,rename):
 if isinstance(f,str):return rename(f)
 return f[0],map_ast(f[1],rename),map_ast(f[2],rename)

def construct(layout):
 add,mul=layout
 axioms=[(name,map_ast(f,lambda x:str(add) if x=='3' else str(mul) if x=='5' else x)) for name,f in base.axioms]
 for (_,old),(_,new) in zip(base.axioms,axioms):
  translated=map_ast(old,lambda x:term(add) if x=='3' else term(mul) if x=='5' else x)
  expanded=map_ast(new,lambda x:term(int(x)) if x.isdigit() else x)
  assert translated==expanded
 assert map_ast(q.F,lambda x:term(add) if x=='3' else term(mul) if x=='5' else x)==q.F
 mac=dict(base.mac)
 for n in set(layout)-{0,1,3,5,7}:mac[str(n)]=sp.serial([d.mac['Z']]+[('CI',1)]*n)
 tokens=[x for _,f in axioms for x in q.tokens(f)]
 emitter=q.balance([mac[x] for x in tokens])
 source=sp.apply_closed_splices(d.base,{(401,3037):emitter,(3044,3045):base.old.goal_builder})
 return axioms,mac,tokens,emitter,source

def model_check(layout,axioms):
 sv=3 if 4 in layout else 2;free3=4 if 4 in layout else 3
 value={0:0,1:sv,2:1,3:free3,4:sv-1}
 av,mv=(value[x] for x in layout);assert len({0,sv,av,mv})==4
 def app(h,x):
  if h==0:return max(x-1,0)
  if h==sv:return x+1
  if h==av:return 16*x+8
  if h==mv:return 16*x+9
  if h%16==8:return (h-8)//16+x
  if h%16==9:return (h-9)//16*x
  return 0
 def literal(n):
  if n==0:return 0
  if n%2:return {1:sv,3:free3}.get(n,0)
  a,b=unpair(n//2);return app(literal(a),literal(b))
 def ev(f,env):
  if isinstance(f,str):return literal(int(f)) if f.isdigit() else env[f]
  op,x,y=f;x,y=ev(x,env),ev(y,env)
  return app(x,y) if op=='A' else x==y if op=='E' else not x or y
 assert all(literal(k)==v for k,v in value.items())
 count=0
 for a in range(8):
  for b in range(8):
   for c in range(4):
    for name,f in axioms:assert ev(f,dict(a=a,b=b,c=c)),(layout,name,a,b,c);count+=1
 assert not ev(q.F,{})
 return {'successor_head':sv,'addition_head':av,'multiplication_head':mv,'free_constant3':free3,'samples':count}

def wrap_ci6(old):
 original=s.sites(old);wrapped=[];inserted=[]
 def visit(t,path=''):
  if s.leaf(t):
   if t==('CI',6) and path.endswith('1'):
    wrapped.append(path);inserted.append(path+'01');return ((t,('CB',1)),('CH',None))
   return t
  return visit(t[0],path+'0'),visit(t[1],path+'1')
 new=visit(old);rows=s.sites(new);G=s.graph_intervals(rows);ix={path:i for i,(path,_,_) in enumerate(rows)}
 mapping={i:ix[path+'00' if path in wrapped else path] for i,(path,_,_) in enumerate(original)}
 reverse={v:k for k,v in mapping.items()};skip={ix[path] for path in inserted}
 def collapse(i):
  while i in skip:i=G[i][1][0]
  return reverse[i]
 for i,(effect,targets) in enumerate(s.graph_intervals(original)):
  e,js=G[mapping[i]];assert e==effect and [collapse(j) for j in js]==targets
 return new,len(wrapped)

def native_pushes(old):
 replacements={d.mac[k]:pa.mac[v] for k,v in [('a','b'),('b','a'),('c','c')]};count=0
 def visit(t):
  nonlocal count
  if t in replacements:count+=1;return replacements[t]
  return t if s.leaf(t) else (visit(t[0]),visit(t[1]))
 new=visit(old);A=s.graph_intervals(s.sites(old));B=s.graph_intervals(s.sites(new));incoming={i:[] for i in range(len(A))}
 for i,(e,js) in enumerate(A):
  for j in js:incoming[j].append(i)
 diff=[i for i in range(len(A)) if A[i]!=B[i]];pairs=0
 while diff:
  i,j=diff.pop(0),diff.pop(0);assert j==i+1
  e1,t1=A[i];e2,t2=A[j]
  assert e1[0]==e2[0]=='increment' and e1[1]!=e2[1]
  assert t1==B[i][1]==[j] and t2==B[j][1] and B[i][0]==e2 and B[j][0]==e1 and incoming[j]==[i]
  pairs+=1
 assert pairs==count
 return new,count

def main():
 output=P/'alias-pricing';output.mkdir(exist_ok=True)
 best=json.loads((P/'q280-summary.json').read_text());control_source=P/best['source']
 control_metrics=s.metrics(s.tree(json.loads(control_source.read_text())))
 reports=[]
 for layout in [(2,3),(3,2),(2,4),(4,2),(3,4),(4,3)]:
  started=time.monotonic();axioms,mac,tokens,emitter,source=construct(layout)
  model=model_check(layout,axioms)
  word_dp.e.mac=mac
  optimized=word_dp.optimize(source,401,401+len(d.flat(emitter)),tokens,width=1,zero_bound=6)
  assert s.graph_intervals(s.sites(source))==s.graph_intervals(s.sites(optimized))
  prepared,wrappers=wrap_ci6(optimized);final,commutations=native_pushes(prepared)
  rows=s.sites(final);assert s.graph_intervals(rows)==s.graph_arithmetic(rows)[0]
  raw=s.compact(rows);metric=s.metrics(final);digest=hashlib.sha256(raw).hexdigest()
  if layout==(2,3):assert digest==best['source_sha256'],(digest,best['source_sha256'])
  promising=metric['dag_nodes']<control_metrics['dag_nodes']
  file=None
  if promising:
   file=f'source-a{layout[0]}-m{layout[1]}.sites.json';(output/file).write_bytes(raw)
  report={'layout':layout,'model_head_values':model,'uniform_schema_translations':9,
          'before':s.metrics(source),'after':metric,'CI6_wrappers':wrappers,'increment_commutations':commutations,
          'source_sha256':digest,'promising_by_DAG':promising,'emitted_file':file,'seconds':time.monotonic()-started}
  reports.append(report);print(json.dumps(report),flush=True)
 (output/'pricing.json').write_text(json.dumps({'status':'COMPLETE_BOUNDED_ALIAS_SOURCE_PRICING','base_translation':'Preserved Q283 free addition/multiplication heads; not Q280 alias substitution','control':best['source_sha256'],'results':reports},indent=2)+'\n')

if __name__=='__main__':main()
