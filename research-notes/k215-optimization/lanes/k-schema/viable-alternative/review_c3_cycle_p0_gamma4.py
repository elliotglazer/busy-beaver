"""Independent C3 complete Gamma4 cycle/source audit. Shared DAGs only; no producer execution."""
from pathlib import Path
from functools import lru_cache
from collections import Counter,defaultdict
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];Q=W/'lanes/q-machine/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus';M=W/'lanes/logical-basis/bb195-metatheory';START=time.monotonic()
CP='03f8e8efa5ad80f76fc34d8410f79d4355a1d88ee76b27102d7428eea2ee655f';OP='e85502ee6631cb6d93b8d66fa309fc9f5aa14d3eb1a489a9dfe1877522da5440';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';AP='c7c6d53bded9484ab0ae9fbe4643bf8812906551eaba60790662ddb55d467953'
def load(p,pin):
 r=p.read_bytes();assert len(r)<3*2**20 and hashlib.sha256(r).hexdigest()==pin;return json.loads(r)
C=load(Q/'native-c3-cycle-p0-gamma4-certificate.json',CP);O=load(E/'native-actual-c2-p-gamma4-conversion-certificate.json',OP);P=load(H/'native-neighborhood-probe-change-certificate.json',PP);X=load(H/'x0-full-definition-block-v1.json',XP);A=load(Q/'native-c3-cycle-p-outer-certificate.json',AP)
assert len(O['templates'])==98 and O['templates'][:97]==P['templates'] and O['terms'][:len(P['terms'])]==P['terms']
old=O['templates'][-1];assert old['name']=='oldAlignedP0Gamma4ToActualC2P0Gamma4' and len(old['proof'])==26551 and len(old['disequalities'])==177 and not(old['parameters']or old['guards'])
class Ops:
 def __init__(self,c):self.t=c['terms'];self.f=self.t.index(['NUM',1])
 def num(self,j):t=self.t[j];assert t[0]=='NUM' and type(t[1])is int;return t[1]
 def im(self,j):t=self.t[j];assert t[0]=='I';return t[1:]
 def neg(self,j):a,b=self.im(j);assert b==self.f;return a
 def both(self,j):a,b=self.im(self.neg(j));return a,self.neg(b)
 def iff(self,j):a,b=self.both(j);x,y=self.im(a);assert self.im(b)==[y,x];return x,y
 def q(self,j):t=self.t[j];assert t[0]=='Q';return self.num(t[1]),t[2]
 def allD(self,j,n=None):v,b=self.q(j);assert n is None or v==n;d,b=self.im(b);self.dom(d,v);return v,d,b
 def ex(self,j,n=None):v,b=self.q(self.neg(j));assert n is None or v==n;return v,self.neg(b)
 def exD(self,j):v,b=self.ex(j);d,b=self.both(b);self.dom(d,v);return v,b
 def atom(self,j,x,y):t=self.t[j];assert t[0]=='R' and [self.num(t[1]),self.num(t[2])]==[x,y]
 def dom(self,j,x):q,b=self.q(j);assert q not in(1,x);a,b=self.im(b);self.atom(a,1,q);self.atom(b,x,q)
 def nb(self,j,x,y,probe):
  a,b=self.both(j);qa,aa=self.q(a);qb,bb=self.q(b);assert qa==qb==probe and probe not in(x,y)
  r,s=self.iff(aa);self.atom(r,x,probe);self.atom(s,y,probe);r,s=self.iff(bb);self.atom(r,probe,x);self.atom(s,probe,y)
 def sing(self,j,x,s,probe):k,_,b=self.allD(j);assert k not in(1,x,s);a,b=self.iff(b);self.atom(a,s,k);self.nb(b,k,x,probe)
 def dbl(self,j,x,y,s,probe):
  k,_,b=self.allD(j);assert k not in(1,x,y,s);a,b=self.iff(b);self.atom(a,s,k);n,c=self.im(b);self.nb(self.neg(n),k,x,probe);self.nb(c,k,y,probe)
 def pair(self,j,x,y,p,probe):
  s,j=self.exD(j);t,j=self.exD(j);assert s!=t and not({s,t}&{1,x,y,p})
  a,b=self.both(j);c,d=self.both(b);self.sing(a,x,s,probe);self.dbl(c,x,y,t,probe);self.dbl(d,s,t,p,probe)
 def app(self,j,row,x,y,probe):p,b=self.exD(j);assert p not in(1,row,x,y);a,b=self.both(b);self.atom(a,row,p);self.pair(b,x,y,p,probe)
 def well(self,j,row,support,probe):
  p,_,b=self.allD(j);x,_,b=self.allD(b);y,_,b=self.allD(b)
  assert len({1,row,support,p,x,y})==6
  ant,con=self.im(b);a,pr=self.both(ant);self.atom(a,row,p);self.pair(pr,x,y,p,probe)
  a,b=self.both(con);self.atom(a,support,x);self.atom(b,support,y)
 def gamma4(self,j,source,labels,probe):
  row,b=self.exD(j);support,b=self.exD(b);assert (row,support)==labels[:2]
  assert len({1,source,row,support})==4
  well,fil=self.both(b);self.well(well,row,support,probe)
  x,_,b=self.allD(fil,labels[2]);y,_,b=self.allD(b,labels[3]);assert len({1,source,row,support,x,y})==6
  output,condition=self.iff(b);inp,equality=self.both(condition)
  self.app(output,row,x,y,probe);self.app(inp,source,x,y,probe);self.nb(equality,x,y,probe)
  return {'typed_existential_labels':[row,support],'member_labels':[x,y],'source_row':source,'probe':probe,'Well':well,'Filter':fil,'output_App':output,'input_App':inp,'neighborhood':equality}
 def subset(self,j,u,v,labels,probe):
  x,_,b=self.allD(j,labels[0]);y,_,b=self.allD(b,labels[1]);assert len({1,u,v,x,y})==5
  left,right=self.im(b);self.app(left,u,x,y,probe);self.app(right,v,x,y,probe)
  return {'member_labels':[x,y],'source_row':u,'target_row':v,'probe':probe,'App_terms':[left,right]}
xo=Ops(X);j=X['roots']['X0Inverse_X17'];source_guards=[]
for label,count in((19,0),(20,4),(21,0),(22,3)):
 _,dom,j=xo.allD(j,label);source_guards.append(dom)
 for _ in range(count):g,j=xo.im(j);source_guards.append(g)
bij,out=xo.im(j);assert (bij,out)==(13761,14002)
_,b=xo.ex(out,23);_,b=xo.both(b);_,b=xo.ex(b,24);_,b=xo.both(b);_,b=xo.both(b);canonicalP,_=xo.both(b);assert canonicalP==5042
_,_,b=xo.allD(canonicalP,25);_,_,b=xo.allD(b,26);canonicalWell,b=xo.im(b);canonicalSubset,canonicalP0=xo.im(b);assert (canonicalSubset,canonicalP0)==(4060,5036)
ao=Ops(A);alignedP=A['definitions']['OuterAlignedOldP24_25'];_,_,b=ao.allD(alignedP,25);_,_,b=ao.allD(b,26);oldWell,b=ao.im(b);oldSubset,oldP0=ao.im(b);assert (oldSubset,oldP0)==(8724,9148) and oldP0==A['definitions']['CommonCaptureSafeP0']
def clauses(op,j):
 out=[]
 for _ in range(10):a,j=op.both(j);out.append(a)
 out.append(j);return out
canonicalClauses=clauses(xo,canonicalP0);oldClauses=clauses(ao,oldP0);canonicalGamma4=canonicalClauses[4];oldGamma4=oldClauses[4]
assert (oldGamma4,canonicalGamma4)==(8884,4446)
source_shapes={'canonical':xo.gamma4(canonicalGamma4,25,(27,28,29,30),4096),'aligned_old':ao.gamma4(oldGamma4,25,(23,24,6,7),100)}
# Compact structural signatures bind across term tables without named-index casts.
signatures={}
def signature(c,j):
 @lru_cache(None)
 def go(i):
  t=c['terms'][i];k=tuple(t)if t[0]in('NUM','VAR')else(t[0],go(t[1]),go(t[2]))
  if k not in signatures:signatures[k]=len(signatures)
  return signatures[k]
 return go(j)
cycle=lambda n:n+1 if 22<=n<64 else(22 if n==64 else n)
assert {cycle(n)for n in range(22,65)}==set(range(22,65)) and cycle(0)==0 and cycle(1)==1
parents={s['name']:s for s in P['templates']};pt=P['terms'];ot=O['terms'];roles={}
def param_roles(sc):
 seen=set();out=defaultdict(set)
 def walk(j,kind):
  if(j,kind)in seen:return
  seen.add((j,kind));t=pt[j]
  if t[0]=='VAR':out[j].add(kind);return
  if t[0]=='NUM':assert kind=='label'or t[1]==1;return
  assert kind=='formula';child={'I':('formula','formula'),'Q':('label','formula'),'R':('label','label'),'E':('label','label')}[t[0]]
  walk(t[1],child[0]);walk(t[2],child[1])
 walk(sc['output'],'formula');assert set(out)==set(sc['parameters'])and all(len(v)==1 for v in out.values())
 return tuple(next(iter(out[p]))for p in sc['parameters'])
for row in old['proof']:
 if row['rule']=='CALL' and row['args'][0]not in roles:roles[row['args'][0]]=param_roles(parents[row['args'][0]])
reader=M/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP;body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
def check(c,native=True):
 assert time.monotonic()-START<25
 assert c['parent_certificate_sha256']==PP and c['original_gamma4_certificate_sha256']==OP and c['label_cycle']=={'first':22,'last':64,'last_maps_to':22}
 assert c['canonical_source_sha256']==XP and c['aligned_outer_certificate_sha256']==AP
 assert (c['canonical_P_source_term'],c['canonical_P0_source_term'],c['canonical_gamma4_source_term'],c['aligned_P0_source_term'],c['aligned_gamma4_source_term'],c['conjunct_index'])==(5042,5036,4446,9148,8884,4)
 assert c['source_pin']==O['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 assert len(c['templates'])==98 and c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']
 tt=c['terms'];lookup={tuple(t):i for i,t in enumerate(tt)};assert len(lookup)==len(tt)and len(tt)<50000
 changed=set();formula_numbers=set();visited=set()
 @lru_cache(None)
 def tr(j,kind):
  t=ot[j];visited.add((j,kind))
  if kind=='label':
   assert t[0]=='NUM'and type(t[1])is int
   if cycle(t[1])!=t[1]:changed.add((t[1],cycle(t[1])))
   return lookup['NUM',cycle(t[1])]
  assert kind=='formula'
  if t[0]=='NUM':assert t[1]==1;formula_numbers.add(t[1]);return lookup['NUM',1]
  assert t[0]in('I','Q','R','E')
  a,b={'I':('formula','formula'),'Q':('label','formula'),'R':('label','label'),'E':('label','label')}[t[0]]
  return lookup[t[0],tr(t[1],a),tr(t[2],b)]
 nr=c['templates'][-1];exp=copy.deepcopy(old);exp['name']='c3CycleAlignedP0Gamma4ToCanonical';exp['output']=tr(old['output'],'formula');exp['disequalities']=[[tr(j,'label')for j in pair]for pair in old['disequalities']]
 counts=Counter();call_metadata=0
 for rr,ro in zip(exp['proof'],old['proof']):
  k=ro['rule'];a=ro['args'];counts[k]+=1;rr['formula']=tr(ro['formula'],'formula')
  if k=='MP':rr['args']=copy.deepcopy(a)
  elif k=='GEN':rr['args']=[tr(a[0],'label'),a[1]]
  else:
   assert k=='CALL'and a[0]in roles and len(a[1])==len(roles[a[0]])
   rr['args']=[a[0],[tr(j,kind)for j,kind in zip(a[1],roles[a[0]])],copy.deepcopy(a[2])];call_metadata+=1
 assert nr==exp and c['roots']==[exp['name']]and nr['endpoint']==26550
 assert c['definitions']=={k:tr(j,'formula')for k,j in O['definitions'].items()}
 for a,b in nr['disequalities']:assert tt[a][0]==tt[b][0]=='NUM'and tt[a][1]!=tt[b][1]
 assert formula_numbers=={1}and counts=={'CALL':9374,'GEN':3763,'MP':13414}
 assert changed=={(i,i+1)for i in(22,23,24,26,27,28,29,30,31,32,33,34)}
 @lru_cache(None)
 def fv(j):
  t=tt[j]
  if t[0]=='NUM':assert t[1]==1;return frozenset()
  if t[0]in('R','E'):return frozenset(tt[k][1]for k in t[1:])
  if t[0]=='I':return fv(t[1])|fv(t[2])
  assert t[0]=='Q';return fv(t[2])-{tt[t[1]][1]}
 assert fv(nr['output'])=={1,25}
 d=c['definitions'];assert tt[nr['output']]==['I',d['OldAlignedP0Gamma4'],d['ActualC2P0Gamma4']]
 assert signature(c,d['ActualC2P0Gamma4'])==signature(X,canonicalGamma4)
 assert signature(c,d['OldAlignedP0Gamma4'])==signature(A,oldGamma4)
 co=Ops(c);assert co.gamma4(d['ActualC2P0Gamma4'],25,(27,28,29,30),4096)['source_row']==25
 assert co.gamma4(d['OldAlignedP0Gamma4'],25,(23,24,6,7),100)['source_row']==25
 if native:
  dn,sz,dp,ct=replay(c);assert not ct.get('CODE_ALIAS_R00',0)
 else:dn={}
 return {'templates_replayed':len(dn),'rows_reconstructed':len(nr['proof']),'guards':len(nr['disequalities']),'rule_counts':dict(counts),'CALL_metadata_preserved':call_metadata,'changed_label_values':sorted(changed),'formula_numbers_fixed':sorted(formula_numbers),'free_labels':[1,25],'typed_term_visits':len(visited)}
result=check(C);negative=[]
def reject(name,edit,native=False):
 bad=copy.deepcopy(C);edit(bad)
 try:replay(bad)if native else check(bad,False)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
 else:raise AssertionError(('accepted bad Gamma4 cycle',name))
reject('wrong original proof pin',lambda c:c.__setitem__('original_gamma4_certificate_sha256','0'*64))
reject('wrong aligned outer pin',lambda c:c.__setitem__('aligned_outer_certificate_sha256','0'*64))
reject('different cycle boundary',lambda c:c['label_cycle'].__setitem__('last',63))
reject('wrong canonical P field',lambda c:c.__setitem__('canonical_P_source_term',11490))
reject('wrong canonical Gamma4 field',lambda c:c.__setitem__('canonical_gamma4_source_term',5042))
reject('wrong aligned Gamma4 field',lambda c:c.__setitem__('aligned_gamma4_source_term',0))
reject('wrong conjunct position',lambda c:c.__setitem__('conjunct_index',5))
reject('wrong whole source P0',lambda c:c.__setitem__('aligned_P0_source_term',5036))
reject('changed generic parent',lambda c:c['templates'][0].__setitem__('output',0))
reject('bare target clause',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['ActualC2P0Gamma4']))
reject('changed definition source',lambda c:c['definitions'].__setitem__('ActualC2P0Gamma4',c['definitions']['OldAlignedP0Gamma4']))
def mpbad(c):
 j,r=next((j,r)for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='MP');r['args'][0]=j
reject('structural MP reference changed',mpbad)
def genbad(c):
 r=next(r for r in c['templates'][-1]['proof']if r['rule']=='GEN');r['args'][0]=r['args'][1]
reject('GEN reference treated as label',genbad)
def metabad(c):next(r for r in c['templates'][-1]['proof']if r['rule']=='CALL')['args'][2].append([0,0])
reject('CALL witness metadata changed',metabad)
def argbad(c):
 r=next(r for r in c['templates'][-1]['proof']if r['rule']=='CALL'and any(m=='label'for m in roles[r['args'][0]]));k=roles[r['args'][0]].index('label');r['args'][1][k]=c['terms'].index(['NUM',1])
reject('typed label actual not permuted',argbad)
reject('open HYP',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'))
# These controls use the native reader directly, so rejection does not rely on our row comparison.
for j in(0,29,58,87,116,145,176):reject('required native guard removed '+str(j),lambda c,j=j:c['templates'][-1]['disequalities'].pop(j),True)
# Independent complete-source tests reject inner-witness confusion and a wrong free row.
for name,cert,term,row,labels,probe in [('wrong source relation',X,canonicalGamma4,23,(27,28,29,30),4096),('outer witness substituted for inner',A,oldGamma4,25,(27,28,6,7),100),('member collapse',X,canonicalGamma4,25,(27,28,29,29),4096)]:
 try:Ops(cert).gamma4(term,row,labels,probe)
 except AssertionError:negative.append(name)
 else:raise AssertionError(('source corruption accepted',name))
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C3_CYCLE_P0_GAMMA4_PASS','certificate_sha256':CP,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'original_gamma4_sha256':OP,'parent97_sha256':PP,'native_reader_sha256':RP,'canonical_source_sha256':XP,'aligned_outer_sha256':AP,'reconstruction':result,'source_binding':{'canonical_C3_P':canonicalP,'canonical_P0':canonicalP0,'aligned_old_P0':oldP0,'canonical_Gamma4':canonicalGamma4,'aligned_old_Gamma4':oldGamma4,'all_canonical_clauses':canonicalClauses,'all_aligned_old_clauses':oldClauses,'canonical_output':out,'source_guard_path':source_guards,'expanded_typed_filter_Well_App_Pair_Nb_checks':source_shapes,'literal_joins':True},'CALL_parameter_roles':{k:list(v)for k,v in roles.items()},'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'One exact complete Gamma4 clause8884 -> canonical4446 from whole aligned P0_9148 and literal P0_5036. No other P0 clauses, full P/U, old-C3 antecedent alpha, C3 or kernel claim.'}
outfile=H/'c3-cycle-p0-gamma4-independent-check.json';assert not outfile.exists();outfile.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items()if k!='CALL_parameter_roles'},indent=2))
