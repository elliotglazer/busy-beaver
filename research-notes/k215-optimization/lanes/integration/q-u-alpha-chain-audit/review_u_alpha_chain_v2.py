"""Source/metadata continuity of four existing U transports. No native replay."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
import hashlib,json,time
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';QM=W/'lanes/q-machine/viable-alternative'
seen={}
def load(p,pin=None):
 raw=p.read_bytes();assert len(raw)<3*1048576;actual=hashlib.sha256(raw).hexdigest();assert pin is None or actual==pin
 c=json.loads(raw);assert len(c.get('terms',[]))<50000
 seen[str(p.relative_to(W)).replace('\\','/')]={'sha256':actual,'bytes':len(raw),'terms':len(c.get('terms',[]))};return c
def record(p,pin=None):
 raw=p.read_bytes();actual=hashlib.sha256(raw).hexdigest();assert len(raw)<3*1048576 and(pin is None or actual==pin)
 seen[str(p.relative_to(W)).replace('\\','/')]={'sha256':actual,'bytes':len(raw)};return raw.decode('utf-8-sig')
X=load(K/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f')
O=load(K/'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad')
Hproof=load(K/'native-whole-c2-u-forward-linked-certificate.json','2b7f0c3c760222d6590cca99f8284b8f69859f609d588a74e342407a16c094bf')
Spec=load(E/'native-whole-c2-u-specialization22-to27-linked-certificate.json','aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6')
ts=[];pool={}
def mk(*t):
 if t not in pool:assert len(ts)<50000;pool[t]=len(ts);ts.append(t)
 return pool[t]
N=lambda n:mk('NUM',n);I=lambda a,b:mk('I',a,b);Q=lambda n,b:mk('Q',N(n),b);F=N(1)
NEG=lambda a:I(a,F);AND=lambda a,b:NEG(I(a,NEG(b)));EX=lambda n,b:NEG(Q(n,NEG(b)))
def read(c,root):
 @lru_cache(None)
 def go(j):
  t=c['terms'][j];assert t[0]in('NUM','I','Q','R','E')
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0;return N(t[1])
  assert len(t)==3 and all(type(x)is int and 0<=x<j for x in t[1:]);return mk(t[0],go(t[1]),go(t[2]))
 return go(root)
def imp(j):assert ts[j][0]=='I';return ts[j][1:]
def both(j):
 a,f=imp(j);assert f==F;a,b=imp(a);b,f=imp(b);assert f==F;return a,b
def ad(j,n):assert ts[j][:2]==('Q',N(n));return imp(ts[j][2])
def ex(j,n):
 q,f=imp(j);assert f==F and ts[q][:2]==('Q',N(n));b,f=imp(ts[q][2]);assert f==F;return b
@lru_cache(None)
def free(j):
 t=ts[j]
 if t[0]=='NUM':assert j==F;return frozenset()
 if t[0]in('R','E'):return frozenset(ts[v][1]for v in t[1:])
 if t[0]=='I':return free(t[1])|free(t[2])
 return free(t[2])-{ts[t[1]][1]}
@lru_cache(None)
def labels(j):
 t=ts[j]
 if t[0]=='NUM':return frozenset()
 if t[0]in('R','E'):return frozenset(ts[v][1]for v in t[1:])
 if t[0]=='I':return labels(t[1])|labels(t[2])
 return labels(t[2])|{ts[t[1]][1]}
captures=[]
@lru_cache(None)
def sub(j,a,b):
 if a==b or a not in free(j):return j
 t=ts[j]
 if t[0]in('R','E'):return mk(t[0],*[N(b if ts[v][1]==a else ts[v][1])for v in t[1:]])
 if t[0]=='I':return I(sub(t[1],a,b),sub(t[2],a,b))
 assert t[0]=='Q';v=ts[t[1]][1];body=t[2]
 if v==b:
  fresh=max(labels(body)|{a,b})+1;captures.append([a,b,v,fresh]);body=sub(body,v,fresh);v=fresh
 return Q(v,sub(body,a,b))
# Recover canonical C2 U from the complete original X0, not a producer field label.
j=read(X,X['roots']['X0Constant_X17'])
for z in(19,20,21):_,j=ad(j,z)
for _ in range(5):_,j=imp(j)
_,j=both(ex(j,22));_,j=both(ex(j,23));_,j=both(j);_,j=both(j);nu,_=both(j)
assert nu==read(X,13199)and nu!=read(X,9325)
sc=next(t for t in O['templates']if t['name']=='c2Coordinates_emptySourceHasTypedUConstantMapWitnessFixed')
_,j=imp(read(O,sc['output']));_,j=both(ex(j,22));payload,_=both(ex(j,23));_,j=both(payload);_,j=both(j);_,j=both(j);ou,_=both(j)
assert ou==read(O,18676)
H=I(ou,nu);assert H==read(Hproof,Hproof['output'])and free(H)=={1,22}
H27=sub(H,22,27);assert read(Spec,Spec['output'])==I(Q(22,H),H27)
assert captures==[[22,27,27,4097]]
old27,U0=imp(H27);assert U0==sub(nu,22,27)and free(U0)=={1,27}
# Reconstruct each selected lexical change and its complete surrounding context.
cap0=len(captures);assert ts[U0][:2]==('Q',N(24));a0=ts[U0][2];b0=sub(a0,24,29);U1=Q(29,b0)
assert captures[cap0:]==[[24,29,29,4097],[24,29,29,4097]]
dr,support25=ad(U1,29);assert ts[support25][:2]==('Q',N(25));a1=ts[support25][2]
cap1=len(captures);b1=sub(a1,25,30);U2=Q(29,I(dr,Q(30,b1)));assert len(captures)==cap1
_,j=ad(U2,29);ds,j=ad(j,30);wi,j=imp(j);pi,oldex=imp(j);payload=ex(oldex,26);a2=NEG(payload)
cap2=len(captures);b2=sub(a2,26,31);newex=NEG(Q(31,b2));U3=Q(29,I(dr,Q(30,I(ds,I(wi,I(pi,newex))))))
assert captures[cap2:]==[[26,31,31,4097]]
chain_captures=list(captures);assert sub(b2,31,26)!=a2
inverse_probe_captures=captures[len(chain_captures):];captures[:]=chain_captures
_,j=ad(U3,29);_,j=ad(j,30);_,j=imp(j);_,j=imp(j);graph=ex(j,31);dg,supp=both(graph);payload=ex(supp,4097);a3=NEG(payload)
cap3=len(captures);b3=sub(a3,4097,32);new_supp=NEG(Q(32,b3));graph_new=EX(31,AND(dg,new_supp));U4=Q(29,I(dr,Q(30,I(ds,I(wi,I(pi,graph_new))))))
assert len(captures)==cap3
chain=[U0,U1,U2,U3,U4];assert all(free(u)=={1,27}for u in chain)
canonical=read(X,9325);assert U4!=canonical
names=['outer24-to29','support25-to30','exist26-to31','existsupport4097-to32']
pins=['1fcfc2ada557f5d56bec1204ce456082670a190e44a27f5f0119ec37d6952591','a653e27d06afca389297f96bb0c46c82e137c77011590fc69530612f8c4a0b39','234f572a69a89c2bd389bbc6c64834cfdd6dfbc5119cb3b8098a46778118a1f5','ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7']
readers=[(M,'first-alpha24-to29'),(QM,'support25-to30'),(M,'exist26-to31'),(M,'existsupport4097-to32')]
steps=[]
for i,(name,pin)in enumerate(zip(names,pins)):
 c=load(E/f'native-canonical-u-{name}-linked-certificate.json',pin);aa,bb=chain[i:i+2]
 assert read(c,c['output'])==I(aa,bb)and c['proof'][c['endpoint']]['formula']==c['output']
 ik,ok=('OriginalSpecializedCanonicalU','Outer29IntermediateU')if i==0 else('InputWholeU','OutputWholeU')
 assert read(c,c['definitions'][ik])==aa and read(c,c['definitions'][ok])==bb
 assert len(c['proof'])==[15,22,39,54][i]
 native=[]
 A,B=[(a0,b0),(a1,b1),(a2,b2),(a3,b3)][i];v,z=[(24,29),(25,30),(26,31),(4097,32)][i]
 expected={'transport':I(mk('E',N(z),N(v)),I(A,B)),'target':I(B,Q(v,B)),'source':I(A,Q(z,A))}if i<2 else{'transport':I(mk('E',N(v),N(z)),I(B,A)),'target':I(A,Q(z,A)),'source':I(B,Q(v,B))}
 for mode in['transport','target','source']:
  p=E/f'native-canonical-u-{name}-{mode}-certificate.json';parent=load(p,c['parent_pins'][mode]);r=parent['templates'][-1]
  assert not r['parameters']and not r['guards']and read(parent,r['output'])==expected[mode]
  native.append({'mode':mode,'path':str(p.relative_to(W)).replace('\\','/'),'sha256':c['parent_pins'][mode],'root':r['name'],'root_rows':len(r['proof']),'guard_count':len(r['disequalities'])})
 rp,stem=readers[i];receipt=rp/f'canonical-u-{stem}-independent-check.json';report=load(receipt)
 assert report['certificate_sha256']==pin and 'PASS'in report['status']
 reader=rp/('review_canonical_u_support25_to30.py'if i==1 else f'check-canonical-u-{stem}-independent.py');record(reader,report.get('reader_sha256',report.get('reviewer_sha256')))
 record(rp/f'canonical-u-{stem}-independent-review.txt')
 steps.append({'step':name,'certificate':str((E/f'native-canonical-u-{name}-linked-certificate.json').relative_to(W)).replace('\\','/'),'sha256':pin,'selector':{'endpoint':c['endpoint'],'output':c['output']},'whole_source_definition':ik,'whole_target_definition':ok,'linked_rows':len(c['proof']),'exact_continuity':True,'native_sources_checked_not_replayed':native,'independent_receipt':str(receipt.relative_to(W)).replace('\\','/'),'independent_status':report['status'],'independent_seconds':report['seconds'],'independent_negative_count':len(report['negative_controls']),'legacy_format':c['format'],'has_export':'export'in c,'has_parent_files':'parent_files'in c})
ops=load(K/'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c')
fields=load(E/'native-canonical-u-four-domain-arrows-certificate.json','d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148')
def uf(j):
 row,j=ad(j,29);support,j=ad(j,30);well,j=imp(j);pp,j=imp(j);dgraph,j=both(ex(j,31));dsupport,j=both(ex(j,32));wo,j=both(j);po,union=both(j);return[row,support,well,pp,dgraph,dsupport,wo,po,union]
assert uf(U4)==[read(fields,j)for j in fields['definitions']['old_fields']]
assert uf(canonical)==[read(X,j)for j in[723,728,3209,8084,1006,1011,4246,9292,9301]]
checkpoint=W/'review/checkpoint-20261113T160006Z-cloud54-and-q-comparisons.json';root=load(checkpoint)
def find_strings(o,path=()):
 if isinstance(o,dict):
  for k,v in o.items():yield from find_strings(v,path+(k,))
 elif isinstance(o,list):
  for k,v in enumerate(o):yield from find_strings(v,path+(k,))
 elif isinstance(o,str):yield(path,o)
ack=[{'path':list(p),'text':v}for p,v in find_strings(root)if'Four canonical outer binder conversions'in v];assert len(ack)==1
# Source artifact is a shared syntax DAG, not a proof and not an expanded tree.
defs={'OriginalCanonicalC2U13199':nu,'OriginalWholeC2UImplication':H,'CaptureSafeH27':H27,'SpecializedOldU':old27,'InitialSpecializedCanonicalU':U0,'AfterOuter24To29':U1,'AfterSupport25To30':U2,'AfterExist26To31':U3,'FinalAlignedIntermediateU':U4,'CanonicalC1U9325':canonical}
terms=[];idx={}
@lru_cache(None)
def put(j):
 t=ts[j];v=t if t[0]=='NUM'else(t[0],put(t[1]),put(t[2]))
 if v not in idx:idx[v]=len(terms);terms.append(list(v))
 return idx[v]
syntax={'format':'source-only-u-alpha-chain-syntax-v1','terms':terms,'definitions':{k:put(v)for k,v in defs.items()},'scope':'Source continuity only; not a proof certificate.'}
raw=(json.dumps(syntax,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(terms)<50000
out=HERE/'source-formulas.json';assert not out.exists();out.write_bytes(raw)
report={'status':'EXACT_SOURCE_CONTINUITY_PASS_NO_NEW_NATIVE_REPLAY','script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_formulas_sha256':hashlib.sha256(raw).hexdigest(),'source_formula_terms':len(terms),'initial':'CaptureSafeS(canonicalC2U13199,22,27), also the consequent of H27','final':'OutputWholeU of ed38b035..., exactly the old_fields U of the four-domain intake','whole_U_free_labels':[1,27],'captures':captures,'steps':steps,'root_historical_acknowledgment':ack,'root_per_step_acceptance':'No separately pinned per-step root acceptance file found in reviewed records; collective independent-check acknowledgment exists.','source_ancestry_and_inventory':seen,'remaining_requirements':['Compose the four actual closed implications with paid native composition; this audit emits no combined proof.','Consume the eventual exact final-aligned-intermediateU -> literal canonicalC1U9325 implication; equality does not replace it.','Legacy transport packets have no named export or parent_files. A consumer must use exact endpoint/output selectors and explicit pinned parent paths, validating their existing CALL/MP/GEN rules; current output-P recursive format gate does not admit them.','Use H27 as oldSpecializedU -> initialCanonicalU, not an unconditional proof of the initial U. Full C1 still needs the separate old-side comparison and witness-level application.'],'seconds':time.monotonic()-START,'native_replay_performed':False,'scope':'Original-source reconstruction, exact endpoint continuity, native-export metadata, and existing evidence inventory only.'}
assert report['seconds']<25
p=HERE/'source-continuity-review.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(json.dumps({'status':report['status'],'seconds':report['seconds'],'steps':len(steps),'inventory_files':len(seen),'source_formula_terms':len(terms),'receipt_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'syntax_sha256':report['source_formulas_sha256']},indent=2))
