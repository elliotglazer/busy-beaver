"""Independent literal source, native proof and consumption review of old PT support."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,sys
START=time.monotonic();W=Path(__file__).resolve().parents[3];OUT=Path(__file__).resolve().parent
K='lanes/k-schema/viable-alternative/';E='lanes/equality-seed/full-q-n-calculus/';M='lanes/logical-basis/bb195-metatheory/'
PINS={
 'candidate':('lanes/integration/q-old-output-pt-support/native-old-output-pt-support-certificate.json','24ddda7de97e15900b1070daa89ca8d102060afedcce1e83051e913a302fcd00'),
 'ops':(K+'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'),
 'specialization':(E+'native-whole-c2-u-specialization22-to27-linked-certificate.json','aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6'),
 'c1':(K+'native-c1-whole-witness-coordinate-certificate.json','4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'),
 'intake':('lanes/integration/q-old-side-next-source-intake/source-intake-v3.json','874ba94307ae81c4c294e9873ffbf4b2ea46f65d1c206a4604ec2790a3945890'),
 'intake_formulas':('lanes/integration/q-old-side-next-source-intake/source-formulas-v3.json','cf6b8eacddc6bdc9f00dc734bf31281aeb9bd4b113b0f21824250e97fbfc8571'),
 'checker':(M+'check-native-library-q218.py','b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'),
 'native_reader':(E+'review_native_implication_transport.py','e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'),
 'native_base':(M+'native-r-only-library-q218.json','3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'),
 'source_audit':(K+'q218-logical-delta-audit.json','a2583eccf6b374f3a90bdde22216e2d537fa88e3efe3bd3b72fb30829b8fcc29'),
 'supported_relations':('lanes/equality-seed/full-q/concrete-interpretation/supported-relations.txt','cbf348431188c84554d5f0173ca67d45a7a75dc19e11e9bd219273c6609064f6'),
 'finite_gamma':('lanes/equality-seed/full-q/concrete-interpretation/finite-comprehension-list.txt','3782eb6fa0d7e0ec0e5dd0228e0bba1a9cb1cc980dd52c7c78ba743f4161f528')}
docs={};inputs={}
for key,(path,pin)in PINS.items():
 raw=(W/path).read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
 inputs[key]={'path':path,'sha256':pin,'bytes':len(raw)}
 if path.endswith('.json'):
  docs[key]=json.loads(raw);z=docs[key].get('terms',[]);n=len(z)if isinstance(z,list)else z
  assert isinstance(n,int)and n<50000;inputs[key]['terms']=n
# A separately written literal DAG reader; no producer or intake helper is imported.
ts=[];pool={}
def mk(*row):
 if row not in pool:pool[row]=len(ts);ts.append(row)
 return pool[row]
def N(v):return mk('NUM',v)
F=N(1)
def I(a,b):return mk('I',a,b)
def Q(v,b):return mk('Q',N(v),b)
def R(a,b):return mk('R',N(a),N(b))
def neg(a):return I(a,F)
def AND(a,b):return neg(I(a,neg(b)))
def EX(v,b):return neg(Q(v,neg(b)))
def at(c):
 @lru_cache(None)
 def go(j):
  assert type(j)is int and 0<=j<len(c['terms']);r=c['terms'][j]
  if r[0]=='NUM':assert len(r)==2 and type(r[1])is int and r[1]>=0;return N(r[1])
  assert r[0]in('I','Q','R','E')and len(r)==3 and all(type(k)is int and 0<=k<j for k in r[1:])
  return mk(r[0],go(r[1]),go(r[2]))
 return go
def pair(j,tag='I'):r=ts[j];assert r[0]==tag;return r[1:]
def both(j):a,f=pair(j);assert f==F;a,b=pair(a);b,f=pair(b);assert f==F;return a,b
def ad(j,v):x,b=pair(j,'Q');assert x==N(v);return pair(b)
def ex(j,v):q,f=pair(j);assert f==F;x,b=pair(q,'Q');assert x==N(v);b,f=pair(b);assert f==F;return b
def ed(j,v):return both(ex(j,v))
@lru_cache(None)
def free(j):
 r=ts[j]
 if r[0]=='NUM':assert j==F;return frozenset()
 if r[0]in('R','E'):return frozenset(ts[x][1]for x in r[1:])
 if r[0]=='I':return free(r[1])|free(r[2])
 assert r[0]=='Q';return free(r[2])-{ts[r[1]][1]}
@lru_cache(None)
def labels(j):
 r=ts[j]
 if r[0]=='NUM':return frozenset()
 if r[0]in('R','E'):return frozenset(ts[x][1]for x in r[1:])
 if r[0]=='I':return labels(r[1])|labels(r[2])
 return labels(r[2])|{ts[r[1]][1]}
captures=[]
@lru_cache(None)
def sub(j,a,b):
 if a==b or a not in free(j):return j
 r=ts[j]
 if r[0]in('R','E'):return mk(r[0],*[N(b if ts[x][1]==a else ts[x][1])for x in r[1:]])
 if r[0]=='I':return I(sub(r[1],a,b),sub(r[2],a,b))
 v=ts[r[1]][1];body=r[2];assert v!=a
 if v==b:
  z=1+max(labels(body)|{a,b});captures.append((a,b,v,z));body=sub(body,v,z);v=z
 return Q(v,sub(body,a,b))
class Read:
 def __init__(self):self.count=Counter()
 def ng(self,j):a,f=pair(j);assert f==F;return a
 def iff(self,j):a,b=both(j);x,y=pair(a);assert pair(b)==(y,x);return x,y
 def q(self,j):v,b=pair(j,'Q');assert ts[v][0]=='NUM';return ts[v][1],b
 def atom(self,j,a,b):assert j==R(a,b)
 def dom(self,j,r):
  p,b=self.q(j);assert p==2 and p not in(1,r);a,b=pair(b);self.atom(a,1,p);self.atom(b,r,p);self.count['domain']+=1
 def alld(self,j):v,b=self.q(j);d,b=pair(b);self.dom(d,v);return v,b
 def exd(self,j):v,b=self.q(self.ng(j));d,b=both(self.ng(b));self.dom(d,v);return v,b
 def nb(self,j,x,y):
  a,b=both(j);p,a=self.q(a);q,b=self.q(b);assert p==q==100 and p not in(x,y)
  u,v=self.iff(a);self.atom(u,x,p);self.atom(v,y,p);u,v=self.iff(b);self.atom(u,p,x);self.atom(v,p,y);self.count['Nb100']+=1
 def sing(self,j,x,s):v,b=self.alld(j);assert v not in(1,x,s);a,b=self.iff(b);self.atom(a,s,v);self.nb(b,v,x)
 def dbl(self,j,x,y,s):
  v,b=self.alld(j);assert v not in(1,x,y,s);a,b=self.iff(b);self.atom(a,s,v);a,b=pair(b);self.nb(self.ng(a),v,x);self.nb(b,v,y)
 def pr(self,j,x,y,p):
  s,j=self.exd(j);t,j=self.exd(j);assert s!=t and not({s,t}&{1,x,y,p});a,b=both(j);b,c=both(b)
  self.sing(a,x,s);self.dbl(b,x,y,t);self.dbl(c,s,t,p)
 def app(self,j,r,x,y):
  p,b=self.exd(j);assert p not in(1,r,x,y);a,b=both(b);self.atom(a,r,p);self.pr(b,x,y,p);self.count['expanded_App']+=1
 def well(self,j,r,s):
  p,b=self.alld(j);x,b=self.alld(b);y,b=self.alld(b);assert len({1,r,s,p,x,y})==6
  a,b=pair(b);a,c=both(a);self.atom(a,r,p);self.pr(c,x,y,p);a,b=both(b);self.atom(a,s,x);self.atom(b,s,y);self.count['Well']+=1
 def subset(self,j,r,s):
  x,b=self.alld(j);y,b=self.alld(b);assert x!=y and not({x,y}&{1,r,s});a,b=pair(b);self.app(a,r,x,y);self.app(b,s,x,y);self.count['Subset']+=1
rd=Read();sp=at(docs['specialization']);ci=at(docs['c1']);ii=at(docs['intake_formulas'])
# Follow actual exported source ancestry rather than trusting positions/definitions.
general,H27=pair(sp(docs['specialization']['output']));v,H=rd.q(general);assert v==22 and H27==sub(H,22,27)
SU,_=pair(H27);assert SU==sp(4047)
cr=next(r for r in docs['c1']['templates']if r['name']=='c1Coordinates_emptySourceHasTypedUCompositionWitnessFixed')
_,j=pair(ci(cr['output']));_,j=ed(j,27);payload,_=ed(j,28);_,j=both(payload);_,j=both(j);_,j=both(j);CU,_=both(j);assert CU==ci(18676)
def fields(u):
 d40,j=ad(u,40);d41,j=ad(j,41);w,j=pair(j);p,out=pair(j)
 d42,j=ed(out,42);d43,j=ed(j,43);ow,j=both(j);pt,un=both(j)
 return[d40,d41,w,p,d42,d43,ow,pt,un]
sf,cf=fields(SU),fields(CU)
assert sf[7]==sp(1111)and cf[7]==ci(7457)
for ff in[sf,cf]:
 for v,j in zip([40,41,42,43],[ff[i]for i in[0,1,4,5]]):rd.dom(j,v)
 rd.well(ff[2],40,41);rd.well(ff[6],42,43)
def pbody(pt,supp):
 d,j=ad(pt,17);rd.dom(d,17);sq=j;d,j=ad(sq,supp);rd.dom(d,supp);w,j=pair(j);ss,p0=pair(j)
 rd.well(w,17,supp);rd.subset(ss,17,42);return sq,d,w,ss,p0
sq,domain,well,subset,p0=pbody(sf[7],20);cqs,cd,cw,css,cp0=pbody(cf[7],21)
assert sq==sp(1109)and pair(sq,'Q')[1]==sp(1108)and cqs==ci(7455)
B=pair(sq,'Q')[1];assert B==I(domain,I(well,I(subset,p0)))and p0==sp(1065)and cp0==ci(7385)and p0!=cp0
prior=len(captures);aligned=sub(B,20,21);assert len(captures)==prior
SRC=Q(21,aligned);TGT=Q(20,B);REQ=I(SRC,TGT)
assert free(SRC)==free(TGT)=={1,17,42}and sub(aligned,21,20)==B
assert 20 not in labels(p0)and 21 in labels(p0)and sub(p0,20,21)==p0
assert aligned==I(cd,I(cw,I(css,p0)))and subset==css
assert ii(docs['intake_formulas']['roots']['MissingReverseSupport'])==REQ
# Explicitly parse all eleven exact preserved clauses and their expanded App/Well terms.
def clauses(j):
 result=[]
 for _ in range(10):a,j=both(j);result.append(a)
 return result+[j]
cs=clauses(p0);assert cs==[sp(j)for j in[297,329,396,436,478,555,621,695,841,924,1035]]
clause_notes=[]
for k,j in enumerate(cs):
 assert free(j)=={1,17}
 params=[]
 if k in[0,1,2,3,6,7,8,9,10]:
  a,j=rd.alld(j);b,j=rd.alld(j);w,j=pair(j);rd.well(w,a,b);params.append([a,b])
  assert params[0]==([24,25]if k==10 else[12,21])
  if k in[2,3,8,9,10]:
   a,j=rd.alld(j);b,j=rd.alld(j);w,j=pair(j);rd.well(w,a,b);params.append([a,b]);assert params[1]==([26,27]if k==10 else[3,14])
 elif k==5:
  a,j=rd.alld(j);b,j=rd.alld(j);params=[[a,b]];assert[a,b]==[28,29]
 out,j=rd.exd(j);supp,j=rd.exd(j);assert[out,supp]==[22,23];w,j=both(j);rd.well(w,out,supp)
 x,j=rd.alld(j);y,j=rd.alld(j);assert[x,y]==[6,7]
 left,right=rd.iff(j);bound,gamma=both(right);rd.app(left,out,x,y);rd.app(bound,17,x,y)
 if k in[0,1]:rd.app(rd.ng(gamma)if k else gamma,12,x,y)
 elif k in[2,3]:
  a,b=pair(gamma)if k==2 else both(gamma);a=rd.ng(a)if k==2 else a;rd.app(a,12,x,y);rd.app(b,3,x,y)
 elif k==4:rd.nb(gamma,x,y)
 elif k==5:a,b=both(rd.ng(gamma));rd.nb(a,x,28);rd.nb(b,y,29)
 elif k in[6,7]:z=x if k==6 else y;rd.app(gamma,12,z,z)
 else:
  eq,j=both(gamma);rd.nb(eq,x,y);z,j=rd.exd(j);a,b=both(j);assert z==30
  if k==8:rd.app(a,12,z,z);rd.app(b,3,z,y)
  elif k==9:rd.app(a,12,z,z);rd.app(b,3,x,z)
  else:rd.app(a,24,x,z);rd.app(b,26,x,z)
 clause_notes.append({'clause':k,'parameter_coordinates':params,'output_coordinates':[out,supp],'members':[x,y]})
# Check the expanded source and target side guards too; the matrix is the same literal node.
asd,aj=pair(aligned);aw,aj=pair(aj);ass,ap0=pair(aj);rd.dom(asd,21);rd.well(aw,17,21);rd.subset(ass,17,42);assert ap0==p0
EXPECTED={'ReverseSupportSourceQ21':SRC,'ReverseSupportTargetQ20':TGT,'SourceBody':aligned,'TargetBody':B,'PreservedP0':p0,'C1OutputPT7457':cf[7],'SpecializedOutputPT1111':sf[7]}
def source_check(c):
 r=at(c);assert c['format']=='native-old-output-pt-support21-to20-v1'
 assert c['parent_certificate_sha256']==PINS['ops'][1]and c['parent_files']=={'native97':PINS['ops'][0]}
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 assert c['source_pins']=={'C1_witness':PINS['c1'][1],'specialization':PINS['specialization'][1]}
 assert c['source_positions']=={'C1_U':18676,'specialized_U':4047,'C1_PT':7457,'specialized_PT':1111,'C1_support_Q21':7455,'specialized_support_Q20':1109,'specialized_body':1108,'C1_P0':7385,'specialized_P0':1065}
 assert c['roots']==['oldOutputPTSupport21To20']and len(c['templates'])==98
 assert c['templates'][:97]==docs['ops']['templates']and c['terms'][:len(docs['ops']['terms'])]==docs['ops']['terms']
 assert {k:r(v)for k,v in c['definitions'].items()}==EXPECTED
 root=c['templates'][-1];assert root['name']==c['roots'][0]and root['parameters']==root['guards']==[]
 assert r(root['output'])==REQ and r(root['proof'][root['endpoint']]['formula'])==REQ
 assert len(root['disequalities'])==64 and all(c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]for a,b in root['disequalities'])
 return root
c=docs['candidate'];root=source_check(c);source_seconds=time.monotonic()-START
# Load only the inspected independent checker's setup; never execute its output writes.
setup=[];checker=W/PINS['checker'][0]
for st in ast.parse(checker.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 setup.append(st)
ns={'__file__':str(checker)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(checker),'exec'),ns);replay=ns['ns']['replay']
nt=time.monotonic();parent_done,_,_,parent_counts=replay(docs['ops']);done,_,_,counts=replay(c);native_seconds=time.monotonic()-nt
assert len(parent_done)==97 and len(done)==98
# Reachability is proof-row sensitive, not merely a template dependency list.
seen=set();todo=[(root['name'],root['endpoint'])];edges=Counter()
while todo:
 name,j=todo.pop()
 if(name,j)in seen:continue
 seen.add((name,j));row=done[name]['proof'][j];rule=row['rule'];a=row['args'];edges[rule]+=1
 if rule=='CALL':todo.append((a[0],done[a[0]]['endpoint']))
 elif rule=='MP':todo.extend((name,k)for k in a)
 elif rule=='GEN':todo.append((name,a[1]))
 else:assert rule in['R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218']
assert {j for n,j in seen if n==root['name']}==set(range(len(root['proof'])))
# Independently enumerate the literal guard obligations on all calls in the new root.
ct=c['terms'];cpool={tuple(t):j for j,t in enumerate(ct)};root_ne={frozenset(x)for x in root['disequalities']};guard_uses=[]
for j,row in enumerate(root['proof']):
 if row['rule']!='CALL':continue
 name,args,orders=row['args'];callee=done[name];mapping=dict(zip(callee['parameters'],args))
 @lru_cache(None)
 def inst(i):
  if i in mapping:return mapping[i]
  t=ct[i];return cpool[(t[0],inst(t[1]),inst(t[2]))]if t[0]in('I','Q','R','E')else i
 for a,b in callee.get('disequalities',[]):
  a,b=inst(a),inst(b);assert frozenset((a,b))in root_ne
  assert ct[a][0]==ct[b][0]=='NUM'and ct[a][1]!=ct[b][1];guard_uses.append([j,ct[a][1],ct[b][1]])
assert guard_uses
negatives=[]
def reject(label,fn):
 try:fn()
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negatives.append(label)
 else:raise AssertionError(('corruption accepted',label))
def mutate_source(label,fn):
 cc=copy.deepcopy(c);fn(cc);reject(label,lambda:source_check(cc))
mutate_source('wrong parent pin',lambda z:z.__setitem__('parent_certificate_sha256','0'*64))
candidate_c1_p0=c['definitions']['C1OutputPT7457']
for tag in ['Q','I','Q','I','I','I']:
 assert c['terms'][candidate_c1_p0][0]==tag;candidate_c1_p0=c['terms'][candidate_c1_p0][2]
assert at(c)(candidate_c1_p0)==cp0
mutate_source('literal C1 P0_7385 substituted for specialized P0_1065',lambda z:z['definitions'].__setitem__('PreservedP0',candidate_c1_p0))
mutate_source('wrong support target',lambda z:z['definitions'].__setitem__('ReverseSupportTargetQ20',z['definitions']['ReverseSupportSourceQ21']))
mutate_source('unconditional target',lambda z:z['templates'][-1].__setitem__('output',z['definitions']['ReverseSupportTargetQ20']))
mutate_source('body loses domain',lambda z:z['definitions'].__setitem__('TargetBody',z['terms'][z['definitions']['TargetBody']][2]))
mutate_source('wrong original support position',lambda z:z['source_positions'].__setitem__('specialized_support_Q20',7455))
def same(a,b):assert a==b
reject('original target treated as binder-aligned body',lambda:same(B,aligned))
reject('source Well has original support20',lambda:rd.well(aw,17,20))
reject('Subset ambient changed42 to40',lambda:rd.subset(subset,17,40))
# A raw label rename also changes bound21 occurrences and must differ from proper substitution.
@lru_cache(None)
def naive(j,a,b):
 t=ts[j]
 if t[0]=='NUM':return N(b if t[1]==a else t[1])
 return mk(t[0],naive(t[1],a,b),naive(t[2],a,b))
assert naive(aligned,21,20)!=B
reject('global label rename changes internal bound21',lambda:same(naive(aligned,21,20),B))
for label,edit in[
 ('missing native disequalities',lambda z:z['templates'][-1].__setitem__('disequalities',[])),
 ('unpaid ALPHA rule',lambda z:z['templates'][-1]['proof'][0].__setitem__('rule','ALPHA')),
 ('open HYP rule',lambda z:z['templates'][-1]['proof'][0].__setitem__('rule','HYP')),
 ('circular CALL',lambda z:next(r for r in z['templates'][-1]['proof']if r['rule']=='CALL')['args'].__setitem__(0,root['name'])),
 ('future MP premise',lambda z:next(r for r in z['templates'][-1]['proof']if r['rule']=='MP')['args'].__setitem__(0,len(root['proof']))),
 ('wrong GEN variable',lambda z:next(r for r in z['templates'][-1]['proof']if r['rule']=='GEN')['args'].__setitem__(0,cpool[('NUM',999)]if('NUM',999)in cpool else cpool[('NUM',1)])),
 ('wrong output formula',lambda z:z['templates'][-1].__setitem__('output',z['definitions']['ReverseSupportSourceQ21'])),
 ('missing consumed row',lambda z:z['templates'][-1]['proof'].pop(0))]:
 cc=copy.deepcopy(c);edit(cc);reject(label,lambda:replay(cc))
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_OLD_OUTPUT_PT_SUPPORT_PASS','reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'inputs':inputs,'exact_arrow':'Q21(S(B1108,20,21)) -> Q20(B1108)','free_labels':[1,17,42],'raw_ancestry_reconstructed':True,'body':'D20 -> Well17_20 -> Subset17_42 -> P0_1065','outer_substitution_capture_events':0,'internal_bound21_preserved':True,'P0_label20_absent':True,'eleven_clauses_preserved_literally':True,'clauses':clause_notes,'expanded_source_grammar_counts':dict(rd.count),'C1_guard_alignment_exact':True,'C1_P0_7385_still_distinct_from_specialized1065':True,'native':{'templates':len(done),'stored_rows':sum(len(s['proof'])for s in done.values()),'root_rows':len(root['proof']),'root_rows_reachable':sum(n==root['name']for n,j in seen),'reachable_closure_rows':len(seen),'reachable_templates':len({n for n,j in seen}),'all_rules':dict(counts),'reachable_rules':dict(edges),'root_literal_guards':len(root['disequalities']),'checked_root_call_guard_uses':len(guard_uses),'distinct_used_literal_pairs':len({tuple(sorted(g[1:]))for g in guard_uses}),'parent_replayed_separately':True},'negative_controls':negatives,'timing':{'source_seconds':source_seconds,'positive_native_seconds':native_seconds,'aggregate_seconds':time.monotonic()-START},'scope':'Independent finite source/native/consumption review of this single exact support implication. No producer helper imports. Source and intake files are syntax authorities, not theorem premises. No reverse P0, full PT, old-U, C1/X0, machine or kernel claim. Root acceptance remains separate.'}
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
if '--check-only'not in sys.argv:
 with(OUT/'review-v2.json').open('xb')as f:f.write(raw)
print(json.dumps({'status':report['status'],'reviewer_sha256':report['reviewer_sha256'],'receipt_sha256':hashlib.sha256(raw).hexdigest(),'native':report['native'],'negative_controls':len(negatives),'timing':report['timing']},indent=2))
