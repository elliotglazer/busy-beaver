from pathlib import Path
import sys,json,hashlib,itertools,collections,time
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent;O=H/'fused-witness-orders';O.mkdir(exist_ok=True)
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
P=L/'formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json';data=P.read_bytes();assert hashlib.sha256(data).hexdigest()=='cb95a219e1f4fd9fbd620fd1667312ef31975c24457adf23a01c45fa86aee8bb'
base=e.s.tree(json.loads(data));heads,_=e.parse(base,503,2258);fixed={name:heads[i][0]for name,i in [('rho6',0),('rho4',1),('rho5',3),('rho2',5)]}
# Reuse closed primitive fragments, including fragments crossing row boundaries.
patterns=collections.defaultdict(list)
for q in e.sp.nodes(base):
 if e.s.boundary(q)==(0,0,False):
  w=e.flat(q)
  if len(w)<=1673:patterns[w[0]].append((w,q))
for k in patterns:patterns[k].sort(key=lambda v:-len(v[0]))
def cover(word):
 at=0;chunks=[]
 while at<len(word):
  for w,q in patterns[word[at]]:
   if word[at:at+len(w)]==w:chunks.append(q);at+=len(w);break
  else:raise ValueError(('uncovered primitive',at,word[at]))
 return chunks

def serial_closed(chunks):return e.sp.serial(chunks)
results=[];best=[];start=time.monotonic()
for perm in itertools.permutations('abc'):
 y,a,d=perm;forms=dict(fixed);forms['W']=e.Nn(e.Q(y,e.I(e.E(y,a),e.Nn(e.I(e.R(a,d),e.R(y,d))))))
 rowtokens={k:e.postfix(v)for k,v in forms.items()}
 for order in itertools.permutations(['rho6','rho4','rho5','rho2','W']):
  tokens=sum((rowtokens[k]for k in order),());word=sum((e.flat(e.mac[k])for k in tokens),());assert len(word)==1673
  chunks=cover(word);replacement=serial_closed(chunks);assert e.flat(replacement)==word
  candidate=e.sp.apply_closed_splices(base,{(503,2258):replacement});m=e.s.metrics(candidate)
  score=(m['dag_nodes'],m['maximum_zero_run'],m['maximum_depth'],len(chunks))
  row={'order':order,'y_a_d':''.join(perm),'metrics':m,'closed_chunks':len(chunks),'score':score}
  results.append(row);best.append((score,len(results)-1,candidate,tokens,forms));best.sort(key=lambda x:x[:2]);best=best[:10]
counts=collections.Counter(r['metrics']['dag_nodes']for r in results)
report={'source_sha256':hashlib.sha256(data).hexdigest(),'count':len(results),'seconds':time.monotonic()-start,'raw_dag_histogram':dict(sorted(counts.items())),'valid_zero_count':sum(r['metrics']['maximum_zero_run']<=6 for r in results),'method':'Longest existing closed-primitive-fragment cover of each fixed row word, preserving cross-row fragments; right-associated cover is a cheap preliminary price, not a final optimal association.','top10':[results[i]for _,i,*_ in best]}
(O/'cheap-result.json').write_text(json.dumps(report,indent=2)+'\n')
# Save only three selected rows for bounded subsequent whole-word DP.
selected=[]
for rank,(score,i,candidate,tokens,forms)in enumerate(best[:3]):
 raw=e.s.compact(e.s.sites(candidate));(O/f'cheap-{rank}.sites.json').write_bytes(raw)
 selected.append({**results[i],'raw_sha256':hashlib.sha256(raw).hexdigest(),'tokens':tokens,'forms':forms})
(O/'selected.json').write_text(json.dumps(selected,indent=2)+'\n')
print(json.dumps(report),flush=True)
