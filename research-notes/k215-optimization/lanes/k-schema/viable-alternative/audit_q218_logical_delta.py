"""Independent bounded source audit of the Q219 EMT -> Q218 TEM bundle.
No optimizer, machine allocation or binary simulation is run.
"""
from pathlib import Path
from functools import cache
import hashlib,itertools,json,datetime,sys
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/q-machine/viable-alternative'
sys.path.insert(0,str(W/'lanes/q-machine/full-first-order'))
import as_baseline as b
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
I=lambda x,y:('I',x,y)
R=lambda x,y:('R',x,y)
E=lambda x,y:('E',x,y)
Q=lambda x,y:('Q',x,y)
N=lambda x:I(x,'F')
And=lambda x,y:N(I(x,N(y)))
Ex=lambda x,y:N(Q(x,N(y)))
@cache
def post(f):
 if isinstance(f,str):return(f,)
 op,x,y=f
 if op=='Q':x,y=y,x
 return post(x)+post(y)+(op,)
@cache
def flat(t):return(t,)if isinstance(t[0],str)else flat(t[0])+flat(t[1])
def cfg(rows):
 spans={}
 for i,(p,op,r)in enumerate(rows):
  for k in range(len(p)+1):
   q=p[:k]
   if q not in spans:spans[q]=[i,i+1]
   else:spans[q][1]=i+1
 def jump(p,bit,n):
  js=[j for j,v in enumerate(p)if v==bit]
  return 0 if len(js)<n else spans[p[:js[-n]]][bit=='0']%len(rows)
 out=[]
 for i,(p,op,r)in enumerate(rows):
  nxt=(i+1)%len(rows)
  if op=='CI':e=['increment',r];ds=[nxt]
  elif op=='CD':e=['decrement',r];ds=[jump(p,'0',1),nxt]
  elif op=='CB':e=['identity'];ds=[jump(p,'0',r)]
  elif op=='CC':e=['identity'];ds=[jump(p,'1',r)]
  else:assert op=='CH';e=['halt'];ds=[]
  out.append([e,ds])
 return out
sym=I(E('a','b'),E('b','a'))
vacE=I(E('a','b'),Q('c',E('a','b')))
vacM=I(R('a','b'),Q('c',R('a','b')))
w=E('a','b');u=R('a','b')
X,Y,Z=R(w,u),R('a',u),E(u,'b')
T=Ex(w,Q(u,And(I(I(Y,Z),X),I(X,I(Y,Z)))))
C3=lambda A,B,C:N(I(A,I(B,N(C))))
old_bundle=C3(vacE,vacM,T);new_bundle=C3(T,vacE,vacM)
oldsource=M/'q-full219/source.sites.json';newsource=M/'q219-bundle-TEM.sites.json'
assert sha(oldsource)=='fbe5b7a86e142590cc8bbd919bcd32a3988c914e070933fd8b815e09da9a83c4'
assert sha(newsource)=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
rows={};graphs={};records={}
for n,path,bundle in [(219,oldsource,old_bundle),(218,newsource,new_bundle)]:
 rs=json.loads(path.read_text());tree=b.s.tree(rs);g=cfg(rs)
 assert len(rs)==4702
 assert g==b.s.graph_intervals(rs)==b.s.graph_arithmetic(rs)[0]
 forms=(sym,bundle);tokens=post(sym)+post(bundle)
 actual,_=b.pa.parse(tree,2258,4548)
 assert actual==[(sym,2258,2449),(bundle,2449,4548)]
 assert tuple((op,r)for _,op,r in rs[2258:4548])==sum((flat(b.mac[t])for t in tokens),())
 canonical=b.sp.apply_closed_splices(b.pa.tree,{(2258,3658):b.sp.serial([b.mac[t]for t in tokens])})
 assert flat(tree)==flat(canonical)
 assert g==cfg(b.s.sites(canonical))
 # All formula constructors pop two codes and push one; all leaves push one.
 effects=[]
 for f in forms:
  depth=0;peak=0
  for token in post(f):
   if token in ('I','R','E','Q'):assert depth>=2;depth-=1
   else:depth+=1
   peak=max(peak,depth)
  assert depth==1
  effects.append({'net_pushes':depth,'peak_local_code_depth':peak})
 rows[n]=rs;graphs[n]=g
 records[n]={'source':str(path.relative_to(W)),'source_sha256':sha(path),'metrics':b.s.metrics(tree),
             'forms':forms,'emitter_interval':[2258,4548],'symmetry_interval':[2258,2449],
             'guarded_bundle_interval':[2449,4548],'parsed_forms_exact':True,
             'canonical_primitive_word_and_CFG':True,'formula_stack_effects':effects}
# The only replaced formula is the final guarded bundle, not any earlier head.
outside=list(range(2449))+list(range(4548,4702))
for i in outside:
 assert rows[219][i][1:]==rows[218][i][1:]
 assert graphs[219][i]==graphs[218][i]
# Coarser original-source boundary remains identical as well.
assert len(list(range(2258))+list(range(4548,4702)))==2412
# Same exact components: syntactic extraction, not just truth-functional testing.
def unbundle(f):
 assert f[0]=='I'and f[2]=='F'
 core=f[1];assert core[0]=='I'and core[2][0]=='I'
 a=core[1];bb=core[2][1];nc=core[2][2];assert nc[0]=='I'and nc[2]=='F'
 return a,bb,nc[1]
assert unbundle(old_bundle)==(vacE,vacM,T)
assert unbundle(new_bundle)==(T,vacE,vacM)
truth=[]
imp=lambda x,y:(not x)or y
conj=lambda a,c,d:not imp(a,imp(c,not d))
for e,m,t in itertools.product([False,True],repeat=3):
 old=conj(e,m,t);new=conj(t,e,m)
 assert old==new==(e and m and t)
 truth.append({'E':e,'M':m,'T':t,'EMT':old,'TEM':new})
# The permutation even holds with F treated as an arbitrary atom.
general_truth=[]
for e,m,t,f in itertools.product([False,True],repeat=4):
 old=imp(imp(e,imp(m,imp(t,f))),f)
 new=imp(imp(t,imp(e,imp(m,f))),f)
 assert old==new
 general_truth.append({'E':e,'M':m,'T':t,'F':f,'EMT':old,'TEM':new})
pins=[Path(__file__),Path(b.__file__),Path(b.pa.__file__),Path(b.s.__file__),Path(b.sp.__file__),
      M/'price_q219_bundle_order.py',M/'q-full219/artifact.json',
      W/'lanes/q-machine/full-first-order/as-command-words.json',
      H/'q219-logical-delta-review.txt',H/'q219-logical-delta-audit.json']
r={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
   'status':'PASS_SOURCE_AND_CONVENTIONAL_LOGICAL_DELTA',
   'scope':'Exact EMT/TEM source and finite classical adapter; excludes literal table/runtime checks and kernel/internal arithmetic claims.',
   'sources':records,'unchanged_outside_final_bundle_instructions_and_edges':len(outside),
   'inherited_original_source_outside_instructions':2412,
   'exact_component_permutation':['T','E','M'],'truth_table':truth,
   'arbitrary_F_truth_table':general_truth,
   'top_stack_layout_unchanged':True,'original_nine_heads_preserved':True,
   'pins':[{'path':str(p.relative_to(W)),'sha256':sha(p)}for p in pins]}
if '--write'in sys.argv:(H/'q218-logical-delta-audit.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps({'status':r['status'],'source_sha256':sha(newsource),'unchanged_outside_final_bundle':len(outside),
                  'source_metrics':records[218]['metrics'],'truth_cases':len(truth),'arbitrary_F_cases':len(general_truth),'top_stack_layout_unchanged':True}))
