"""Price exact unary negation within Q218/m8 theory emitters only."""
import json,time,hashlib,sys
import price_adjunction as base
b=base.b;H=base.HERE;sys.path.insert(0,str(H.parent));import binary_parser_core as core
inc=('CI',1);four=((inc,inc),(inc,inc));neg=(b.pa.mac['I'][1],(four,four));mac=dict(b.mac);mac['NEG']=neg;b.mac=mac;base.word_dp.e.mac=mac
P=lambda a,z:(a+z)*(a+z+1)//2+z
cases=0
for a in range(25):
 for tail in[0,3,18]:
  initial=[13,a,tail,23,29,31,0,0,37];final,steps=core.execute(neg,initial,200000)
  assert final==[13,4*P(a,1),tail,23,29,31,0,0,37];cases+=1

def tokens(f):
 if isinstance(f,str):return[f]
 op,a,z=f
 if op=='I'and z=='F':return tokens(a)+['NEG']
 if op=='Q':a,z=z,a
 return tokens(a)+tokens(z)+[op]

def imm(x):return tuple(imm(v)for v in x)if isinstance(x,list)else x
sym=b.I(b.E('a','b'),b.E('b','a'));u=b.E('a','b');v=b.R('a','b');X,Y,Z=b.R(u,v),b.R('a',v),b.E(v,'b')
theory=b.Ex(u,b.Q(v,b.And(b.I(b.I(Y,Z),X),b.I(X,b.I(Y,Z)))))
bundle=b.N(b.I(theory,b.I(b.eq_vac,b.N(b.mem_vac))))
h5=b.N(b.Q('b',b.I(b.E('a','b'),b.N(b.E('b','a')))))
records=[]
for name,forms,spans in[('q218',[[sym,bundle]],[(2258,3658)]),('m8',[[h5],[bundle]],[(1677,1908),(2258,3658)])]:
 words=[[t for f in fs for t in tokens(f)]for fs in forms]
 edits={span:b.balanced([mac[t]for t in word])for span,word in zip(spans,words)}
 canonical=b.sp.apply_closed_splices(b.pa.tree,edits);tree=canonical;start=time.monotonic();delta=0;actual=[]
 for(lo,hi),word in zip(spans,words):
  length=sum(b.sp.size(mac[t])for t in word);a=lo+delta;z=a+length
  tree=base.word_dp.optimize(tree,a,z,word,width=1,zero_bound=6);actual.append((a,z));delta+=length-(hi-lo)
 rows=b.s.sites(tree);g=b.s.graph_intervals(rows);assert b.pa.flat(tree)==b.pa.flat(canonical)
 assert g==b.s.graph_intervals(b.s.sites(canonical))==b.s.graph_arithmetic(rows)[0]
 es=[(lo,hi,b.sp.size(edits[lo,hi]))for lo,hi in spans]
 def mp(i):return i+sum(n-(z-a)for a,z,n in es if z<=i)
 def target(i):
  for a,z,n in es:
   if a<=i<z:assert i==a
  return mp(i)
 outside=0
 for i,(effect,ds)in enumerate(b.s.graph_intervals(b.pa.rows)):
  if any(lo<=i<hi for lo,hi in spans):continue
  assert rows[mp(i)][1:]==b.pa.rows[i][1:]and g[mp(i)]==[effect,[target(j)for j in ds]];outside+=1
 raw=b.s.compact(rows);source=H/(name+'-unary-neg.sites.json');source.write_bytes(raw)
 record={'name':name,'source':str(source),'source_sha256':hashlib.sha256(raw).hexdigest(),'metrics':b.s.metrics(tree),'forms':forms,'tokens':words,'actual_spans':actual,'outside_checked':outside,'seconds':time.monotonic()-start,'neg_calls':sum(w.count('NEG')for w in words),'macro_cases':cases,'scope':'Exact numeric negation constructor, I(a,1)=4P(0,a)+8. Formula ASTs unchanged; only emitter implementation. Prefix/scratch invariants inherited from I arithmetic suffix; macro leaves outerstack/r2 and all other live registers fixed.'};records.append(record)
 print(json.dumps({k:record[k]for k in['name','source_sha256','metrics','seconds','neg_calls','outside_checked']}),flush=True)
(H/'unary-neg-price.json').write_text(json.dumps({'status':'SOURCE_CONSTRUCTOR_PRICE','macro_metrics':b.s.metrics(neg),'old_F_I_metrics':b.s.metrics((b.pa.mac['F'],b.pa.mac['I'])),'macro_cases':cases,'records':records},indent=2)+'\n')
