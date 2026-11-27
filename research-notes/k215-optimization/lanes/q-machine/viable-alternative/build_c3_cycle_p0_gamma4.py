"""One typed finite complete P0 Gamma4 reconstruction under a label cycle; no global substitution rule."""
from pathlib import Path
from functools import lru_cache
from collections import Counter,defaultdict
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
OWN=Path(__file__).resolve().parent;W=OWN.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';START=time.monotonic()
OP='e85502ee6631cb6d93b8d66fa309fc9f5aa14d3eb1a489a9dfe1877522da5440';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
def load(p,pin):
 r=p.read_bytes();assert len(r)<3*1048576 and hashlib.sha256(r).hexdigest()==pin;return json.loads(r)
O=load(E/'native-actual-c2-p-gamma4-conversion-certificate.json',OP);P=load(K/'native-neighborhood-probe-change-certificate.json',PP);ot=O['terms'];old=O['templates'][-1];parents={s['name']:s for s in P['templates']}
assert O['templates'][:97]==P['templates']and O['terms'][:len(P['terms'])]==P['terms']and len(O['templates'])==98
assert len(old['proof'])==26551 and len(old['disequalities'])==177 and not(old['parameters']or old['guards'])
assert old['name']=='oldAlignedP0Gamma4ToActualC2P0Gamma4'
cycle={n:n+1 for n in range(22,64)};cycle[64]=22;assert set(cycle)==set(cycle.values())and len(cycle)==43
# Source term tags determine formula/label roles. This packet has no compound labels.
visited=defaultdict(set)
@lru_cache(None)
def refs(j,mode):
 assert time.monotonic()-START<25;visited[j].add(mode);a=ot[j]
 if a[0]=='VAR':return frozenset({(j,mode)}),frozenset()
 if a[0]=='NUM':assert mode=='L'or a[1]==1,('numeric formula constant is not a label',j,a);return frozenset(),frozenset({(a[1],mode)})
 assert mode=='F',('compound numeric label requires a separate audit',j,a)
 assert a[0]in('I','Q','R','E')
 modes={'I':('F','F'),'Q':('L','F'),'R':('L','L'),'E':('L','L')}[a[0]]
 x,n=refs(a[1],modes[0]);y,m=refs(a[2],modes[1]);return x|y,n|m
roles={};numeric=set();row_counts=Counter()
for row in old['proof']:
 rule=row['rule'];row_counts[rule]+=1;vs,nums=refs(row['formula'],'F');assert not vs;numeric.update(nums)
 if rule=='CALL':
  name,args,ws=row['args'];assert name in parents
  if name not in roles:
   sc=parents[name];vr,_=refs(sc['output'],'F');d=defaultdict(set)
   for p,m in vr:d[p].add(m)
   assert set(d)==set(sc['parameters'])and all(len(a)==1 for a in d.values()),('ambiguous or absent parameter role',name)
   roles[name]=[next(iter(d[p]))for p in sc['parameters']]
  assert len(args)==len(roles[name])
  for j,mode in zip(args,roles[name]):vs,nums=refs(j,mode);assert not vs;numeric.update(nums)
 elif rule=='GEN':vs,nums=refs(row['args'][0],'L');assert not vs;numeric.update(nums)
 elif rule=='SYM':
  for j in row['args']:vs,nums=refs(j,'L');assert not vs;numeric.update(nums)
 else:assert rule=='MP'
for j in O['definitions'].values():vs,nums=refs(j,'F');assert not vs;numeric.update(nums)
assert {n for n,m in numeric if m=='F'}=={1}
assert all(ot[j][0]in('NUM','VAR')for j,rs in visited.items()if'L'in rs)
assert all(ot[j][1]not in cycle for j,rs in visited.items()if ot[j][0]=='NUM'and'F'in rs)
terms=copy.deepcopy(P['terms']);pool={tuple(t):i for i,t in enumerate(terms)}
def put(a):
 a=tuple(a)
 if a not in pool:assert len(terms)<50000;pool[a]=len(terms);terms.append(list(a))
 return pool[a]
@lru_cache(None)
def mapped(j,mode):
 assert time.monotonic()-START<25;refs(j,mode);a=ot[j]
 if a[0]=='NUM':return put(('NUM',cycle.get(a[1],a[1])if mode=='L'else a[1]))
 if a[0]=='VAR':return put(a)
 assert mode=='F';m={'I':('F','F'),'Q':('L','F'),'R':('L','L'),'E':('L','L')}[a[0]]
 return put((a[0],mapped(a[1],m[0]),mapped(a[2],m[1])))
new=copy.deepcopy(old);new['name']='c3CycleAlignedP0Gamma4ToCanonical';new['output']=mapped(old['output'],'F');new['disequalities']=[[mapped(j,'L')for j in p]for p in old['disequalities']]
for a,b in new['disequalities']:assert terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]
for r,ro in zip(new['proof'],old['proof']):
 k=ro['rule'];args=ro['args'];r['formula']=mapped(ro['formula'],'F')
 if k=='MP':r['args']=copy.deepcopy(args)
 elif k=='GEN':r['args']=[mapped(args[0],'L'),args[1]]
 elif k=='CALL':r['args']=[args[0],[mapped(j,m)for j,m in zip(args[1],roles[args[0]])],copy.deepcopy(args[2])]
 else:assert k=='SYM';r['args']=[mapped(j,'L')for j in args]
newdefs={k:mapped(j,'F')for k,j in O['definitions'].items()}

# Recover exact fifth clauses from the complete canonical and paid old P0 formulas.
XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';AP='c7c6d53bded9484ab0ae9fbe4643bf8812906551eaba60790662ddb55d467953'
X=load(K/'x0-full-definition-block-v1.json',XP);A=load(OWN/'native-c3-cycle-p-outer-certificate.json',AP)
def rawops(c):
 ts=c['terms'];f=next(i for i,a in enumerate(ts)if a==['NUM',1])
 def im(j):assert ts[j][0]=='I';return ts[j][1:]
 def both(j):a,z=im(j);assert z==f;a,b=im(a);b,z=im(b);assert z==f;return a,b
 def ad(j,n):assert ts[j][0]=='Q'and ts[ts[j][1]]==['NUM',n];return im(ts[j][2])
 def ex(j,n):a,z=im(j);assert z==f and ts[a][0]=='Q'and ts[ts[a][1]]==['NUM',n];b,z=im(ts[a][2]);assert z==f;return b
 return im,both,ad,ex
xi,xb,xa,xe=rawops(X);j=X['roots']['X0Inverse_X17']
for n,count in((19,0),(20,4),(21,0),(22,3)):
 _,j=xa(j,n)
 for _ in range(count):_,j=xi(j)
bij,j=xi(j);assert(bij,j)==(13761,14002)
_,j=xb(xe(j,23));_,j=xb(xe(j,24));_,j=xb(j);canonicalP,_=xb(j);assert canonicalP==5042
_,j=xa(canonicalP,25);_,j=xa(j,26);canonicalWell,j=xi(j);canonicalSubset,canonicalP0=xi(j)
ai,ab,aa,ae=rawops(A);alignedP=A['definitions']['OuterAlignedOldP24_25'];_,j=aa(alignedP,25);_,j=aa(j,26);oldWell,j=ai(j);oldSubset,oldP0=ai(j)

def conjunctions(j,bo):
 out=[]
 for _ in range(10):a,j=bo(j);out.append(a)
 out.append(j);return out
canonicalClauses=conjunctions(canonicalP0,xb);oldClauses=conjunctions(oldP0,ab)
assert oldP0==A['definitions']['CommonCaptureSafeP0']
canonicalGamma4=canonicalClauses[4];oldGamma4=oldClauses[4]
def imported(c,j):
 @lru_cache(None)
 def go(i):
  a=c['terms'][i]
  return put(a)if a[0]in('NUM','VAR')else put((a[0],go(a[1]),go(a[2])))
 return go(j)

assert newdefs['ActualC2P0Gamma4']==imported(X,canonicalGamma4)
assert newdefs['OldAlignedP0Gamma4']==imported(A,oldGamma4)
assert terms[new['output']]==['I',newdefs['OldAlignedP0Gamma4'],newdefs['ActualC2P0Gamma4']]
def free(ts,j):
 @lru_cache(None)
 def f(i):
  a=ts[i]
  if a[0]=='NUM':assert a[1]==1;return frozenset()
  if a[0]in('R','E'):return frozenset(ts[k][1]for k in a[1:])
  if a[0]=='I':return f(a[1])|f(a[2])
  assert a[0]=='Q';return f(a[2])-{ts[a[1]][1]}
 return f(j)
assert free(ot,old['output'])=={1,24}and free(terms,new['output'])=={1,25}
# The complete typed existential remains present; this is not a bare matrix arrow.
ni,nb,na,ne=rawops({'terms':terms});oldBody=ne(newdefs['OldAlignedP0Gamma4'],23);_,oldBody=nb(oldBody);oldBody=ne(oldBody,24)
newBody=ne(newdefs['ActualC2P0Gamma4'],27);_,newBody=nb(newBody);newBody=ne(newBody,28)
cert={'format':'typed-c3-cycle-p0-gamma4-native-v1','source_pin':O['source_pin'],'terms':terms,'templates':copy.deepcopy(P['templates'])+[new],'roots':[new['name']],'parent_certificate_sha256':PP,'original_gamma4_certificate_sha256':OP,'label_cycle':{'first':22,'last':64,'last_maps_to':22},'definitions':newdefs,'canonical_source_sha256':XP,'aligned_outer_certificate_sha256':AP,'canonical_P_source_term':canonicalP,'canonical_P0_source_term':canonicalP0,'canonical_gamma4_source_term':canonicalGamma4,'aligned_P0_source_term':oldP0,'aligned_gamma4_source_term':oldGamma4,'conjunct_index':4,'meaning':'One actual closed full fifth P0 clause at free relation25, from the exact common paid-old P0 to literal C3 P5042 fifth clause. Full typed filter existential and both member binders retained. All native rows reconstructed and replayed, with the same finite22..64 label cycle. No whole P0/P/U or general substitution rule.'}
reader=M/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
def check(c):
 assert c['parent_certificate_sha256']==PP and c['original_gamma4_certificate_sha256']==OP and c['label_cycle']==cert['label_cycle']
 assert c['canonical_source_sha256']==XP and c['aligned_outer_certificate_sha256']==AP
 assert c['canonical_P_source_term']==5042 and c['canonical_P0_source_term']==canonicalP0 and c['canonical_gamma4_source_term']==canonicalGamma4
 assert c['aligned_P0_source_term']==oldP0 and c['aligned_gamma4_source_term']==oldGamma4 and c['conjunct_index']==4
 assert len(c['templates'])==98 and c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']
 assert c['roots']==cert['roots']and c['definitions']==newdefs
 sc=c['templates'][-1];assert sc['name']==new['name']and sc['output']==new['output']and not(sc['parameters']or sc['guards'])
 assert sc['endpoint']==old['endpoint']and len(sc['proof'])==26551
 for a,b in sc['disequalities']:assert c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]
 return replay(c)
done,sizes,depths,counts=check(cert);negative=[]
def reject(name,edit):
 assert time.monotonic()-START<25;c=copy.deepcopy(cert);edit(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
 else:raise AssertionError(('corruption accepted',name))
for i in(0,58,117,176):reject('missing guard '+str(i),lambda c,i=i:c['templates'][-1]['disequalities'].pop(i))
reject('open HYP',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'))
def badmp(c):j,r=next((j,r)for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='MP');r['args'][0]=j
reject('changed structural MP reference',badmp)
reject('changed parent',lambda c:c['templates'][0].__setitem__('output',0))
reject('wrong source certificate',lambda c:c.__setitem__('original_gamma4_certificate_sha256','0'*64))
reject('wrong canonical P source',lambda c:c.__setitem__('canonical_P_source_term',11490))
reject('wrong conjunct position',lambda c:c.__setitem__('conjunct_index',5))
reject('bare canonical clause',lambda c:c['templates'][-1].__setitem__('output',newdefs['ActualC2P0Gamma4']))
j=next(i for i,a in enumerate(ot)if a==['NUM',24])
try:refs(j,'F')
except AssertionError:negative.append('formula numeral24 not treated as a label')
else:raise AssertionError('formula code classified as label')
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-START<25
out=OWN/'native-c3-cycle-p0-gamma4-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C3_CYCLE_P0_GAMMA4_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'original_gamma4_certificate_sha256':OP,'native_parent_sha256':PP,'native_reader_sha256':RP,'canonical_source_sha256':XP,'aligned_outer_certificate_sha256':AP,'canonical_P_source_term':canonicalP,'canonical_P0_source_term':canonicalP0,'canonical_gamma4_source_term':canonicalGamma4,'aligned_P0_source_term':oldP0,'aligned_gamma4_source_term':oldGamma4,'conjunct_index':4,'bytes':len(raw),'terms':len(terms),'templates':len(done),'rows_reconstructed':len(new['proof']),'guard_count':len(new['disequalities']),'unchanged_endpoint_index':new['endpoint'],'rule_counts':dict(row_counts),'CALL_parameter_roles':roles,'formula_numerals_fixed':[1],'compound_label_terms':0,'label_values_changed':[[n,cycle[n]]for n in sorted({n for n,m in numeric if m=='L'}&set(cycle))],'proof_indices_names_witness_metadata_preserved':True,'free_labels_before_after':[[1,24],[1,25]],'typed_existential_binders_before_after':[[22,23],[23,24]],'canonical_typed_existential_binders':[27,28],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'One complete fifth P0 clause (Gamma4) for exact C3 P5042. No complete P0/P or U, no old-C3 antecedent alpha, no new general label-substitution rule.'}
with(OWN/'c3-cycle-p0-gamma4-generation.json').open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({k:v for k,v in report.items()if k!='CALL_parameter_roles'},indent=2))
