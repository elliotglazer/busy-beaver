from pathlib import Path
import sys,json,hashlib,collections
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parents[1]
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'))
import baseline as e
base=e.tree;rows=e.s.sites(base);lo,hi=503,2258;slots=[];paths={};enclosing=[]
def gather(q,p='',i=0):
 j=i+e.sp.size(q);paths.setdefault(q,(p,i,j))
 if i<=lo and hi<=j:enclosing.append((j-i,p,i,j,e.s.boundary(q)))
 if not e.s.leaf(q):gather(q[0],p+'0',i);gather(q[1],p+'1',i+e.sp.size(q[0]))
def selected(q,p='',i=0):
 j=i+e.sp.size(q)
 if j<=lo or hi<=i:return
 if lo<=i and j<=hi:
  assert e.s.boundary(q)==(0,0,False);slots.append((i,j,p,q));return
 selected(q[0],p+'0',i);selected(q[1],p+'1',i+e.sp.size(q[0]))
gather(base);selected(base)
identity=e.sp.apply_closed_splices(base,{(i,j):q for i,j,p,q in slots})
assert identity==base
naive=e.sp.apply_closed_splices(base,{(lo,hi):e.sp.serial([q for i,j,p,q in slots])})
assert e.flat(naive)==e.flat(base)
assert e.s.graph_intervals(e.s.sites(naive))==e.s.graph_intervals(rows)
forms=[x[0] for x in e.parse(base,lo,hi)[0]];f=forms[5];forms[5]=e.I(f[2][1],e.I(f[1],f[2][2]))
w=e.flat(base)[:lo]+sum((e.flat(e.mac[t]) for f in forms for t in e.postfix(f)),())+e.flat(base)[hi:]
pat=collections.defaultdict(list)
for q in e.sp.nodes(base):
 if e.s.boundary(q)==(0,0,False):
  z=e.flat(q);pat[z[0]].append((z,q))
def cover(a,b):
 best={b:(0,[])}
 for i in range(b-1,a-1,-1):
  cs=[]
  for z,q in pat[w[i]]:
   j=i+len(z)
   if j in best and w[i:j]==z:cs.append((1+best[j][0],-len(z),[q]+best[j][1]))
  if cs:n,_,v=min(cs,key=lambda x:x[:2]);best[i]=(n,v)
 return best[a][1] if a in best else None
assert cover(1759,1988) is None
cuts=[1759,1987,2068,2204,2258];detail=[]
for a,b in zip(cuts,cuts[1:]):
 qs=cover(a,b);assert qs is not None
 detail.append({'target_span':[a,b],'pieces':[{'length':e.sp.size(q),'original_path_span':paths[q]}for q in qs]})
out={'status':'OUTER_FRAME_IDENTITY_AUDIT_PASS','source_sha256':hashlib.sha256(e.s.compact(rows)).hexdigest(),'baseline':e.sp.metrics(base),'nine_closed_slots':[{'span':[i,j],'path':p}for i,j,p,q in slots],'slot_identity_exact':identity==base,'naive_serial_slots':e.sp.metrics(naive),'naive_serial_word_and_CFG_equal':True,'minimum_enclosing_subtree':min(enclosing),'h6_nearest_cut_repair':detail,'scope':'Independent decomposition and identity audit only. Shift1988 to1987 closes all four slices but does not establish a zero-run-admissible source or a smaller machine. Emitter owns further layout.'}
(H/'outer-frame-audit.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:out[k]for k in ['status','source_sha256','baseline','naive_serial_slots','slot_identity_exact']}))
