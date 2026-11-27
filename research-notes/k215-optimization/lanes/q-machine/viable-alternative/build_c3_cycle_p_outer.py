"""One typed finite P outer-proof reconstruction under a label cycle; no global substitution rule."""
from pathlib import Path
from functools import lru_cache
from collections import Counter,defaultdict
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
OWN=Path(__file__).resolve().parent;W=OWN.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';START=time.monotonic()
OP='a253d7f2ea526294fe87cf1fb8c02f41e3e965518c8f4e6a45020c3355a920b9';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
def load(p,pin):
 r=p.read_bytes();assert len(r)<3*1048576 and hashlib.sha256(r).hexdigest()==pin;return json.loads(r)
O=load(E/'native-c2-whole-p-both-outer-certificate.json',OP);P=load(K/'native-neighborhood-probe-change-certificate.json',PP);ot=O['terms'];old=O['templates'][-1];parents={s['name']:s for s in P['templates']}
assert O['templates'][:97]==P['templates']and O['terms'][:len(P['terms'])]==P['terms']and len(O['templates'])==98
assert len(old['proof'])==18324 and len(old['disequalities'])==121 and not(old['parameters']or old['guards'])
assert old['name']=='c2WholePBothOuter17_20To24_25'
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
new=copy.deepcopy(old);new['name']='c3CyclePBothOuter17_20To25_26';new['output']=mapped(old['output'],'F');new['disequalities']=[[mapped(j,'L')for j in p]for p in old['disequalities']]
for a,b in new['disequalities']:assert terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]
for r,ro in zip(new['proof'],old['proof']):
 k=ro['rule'];args=ro['args'];r['formula']=mapped(ro['formula'],'F')
 if k=='MP':r['args']=copy.deepcopy(args)
 elif k=='GEN':r['args']=[mapped(args[0],'L'),args[1]]
 elif k=='CALL':r['args']=[args[0],[mapped(j,m)for j,m in zip(args[1],roles[args[0]])],copy.deepcopy(args[2])]
 else:assert k=='SYM';r['args']=[mapped(j,'L')for j in args]
newdefs={k:mapped(j,'F')for k,j in O['definitions'].items()}
# Verify original/new outer formulas structurally, including the free row label.
def fv(ts,j):
 @lru_cache(None)
 def f(i):
  a=ts[i]
  if a[0]=='NUM':assert a[1]==1;return frozenset()
  if a[0]in('R','E'):return frozenset(ts[v][1]for v in a[1:])
  if a[0]=='I':return f(a[1])|f(a[2])
  assert a[0]=='Q';return f(a[2])-{ts[a[1]][1]}
 return f(j)
def outer(ts,j,labels):
 for v in labels:
  assert ts[j][0]=='Q'and ts[ts[j][1]]==['NUM',v];j=ts[j][2];assert ts[j][0]=='I';j=ts[j][2]
 return j
assert fv(ot,old['output'])=={1,22}and fv(terms,new['output'])=={1,23}
outer(terms,newdefs['OriginalP7415'],[17,20]);outer(terms,newdefs['OuterAlignedOldP24_25'],[25,26])
assert terms[new['output']]==['I',newdefs['OriginalP7415'],newdefs['OuterAlignedOldP24_25']]
cert={'format':'typed-c3-cycle-p-outer-native-v1','source_pin':O['source_pin'],'terms':terms,'templates':copy.deepcopy(P['templates'])+[new],'roots':[new['name']],'parent_certificate_sha256':PP,'original_outer_certificate_sha256':OP,'label_cycle':{'first':22,'last':64,'last_maps_to':22},'definitions':newdefs,'meaning':'One actual closed P outer-alpha proof reconstructed at free row23. Definition keys retain original source names, not old numeric coordinates. OriginalP now has outer17/20; OuterAlignedOldP24_25 now has outer25/26. Neither is claimed to be the full canonical C3 P endpoint; old-side alpha and complete P0/guard assembly remain separate.'}
reader=M/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
def check(c):
 assert c['parent_certificate_sha256']==PP and c['original_outer_certificate_sha256']==OP and c['label_cycle']==cert['label_cycle']
 assert len(c['templates'])==98 and c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']
 assert c['roots']==cert['roots']and c['definitions']==newdefs
 sc=c['templates'][-1];assert sc['name']==new['name']and sc['output']==new['output']and not(sc['parameters']or sc['guards'])
 assert sc['endpoint']==old['endpoint']and len(sc['proof'])==18324
 for a,b in sc['disequalities']:assert c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]
 return replay(c)
done,sizes,depths,counts=check(cert)
negative=[]
def reject(name,edit):
 assert time.monotonic()-START<25;c=copy.deepcopy(cert);edit(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
 else:raise AssertionError(('accepted corrupt reconstruction',name))
for i in(0,60,120):reject('missing actual guard '+str(i),lambda c,i=i:c['templates'][-1]['disequalities'].pop(i))
reject('open HYP',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'))
def badmp(c):j,r=next((j,r)for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='MP');r['args'][0]=j
reject('changed structural row reference',badmp)
reject('changed generic parent',lambda c:c['templates'][0].__setitem__('output',0))
reject('wrong input source pin',lambda c:c.__setitem__('original_outer_certificate_sha256','0'*64))
reject('bare aligned conclusion',lambda c:c['templates'][-1].__setitem__('output',newdefs['OuterAlignedOldP24_25']))
# A formula numeral22 would be a code constant, not a renamable label.
j=next(i for i,a in enumerate(ot)if a==['NUM',22])
try:refs(j,'F')
except AssertionError:negative.append('numeral22 in formula role rejected')
else:raise AssertionError('formula code was classified as a label')
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-START<25
out=OWN/'native-c3-cycle-p-outer-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'TYPED_C3_CYCLE_P_OUTER_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'original_outer_certificate_sha256':OP,'native_parent_sha256':PP,'native_reader_sha256':RP,'bytes':len(raw),'terms':len(terms),'templates':len(done),'rows_reconstructed':len(new['proof']),'guard_count':len(new['disequalities']),'unchanged_endpoint_index':new['endpoint'],'rule_counts':dict(row_counts),'CALL_parameter_roles':roles,'formula_numerals_fixed':[1],'compound_label_terms':0,'label_values_changed':[[n,cycle[n]]for n in sorted({n for n,m in numeric if m=='L'}&set(cycle))],'proof_indices_names_witness_metadata_preserved':True,'free_row_before_after':[22,23],'outer_binders_before_after':[[24,25],[25,26]],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'One finite reconstructed outer P proof. No whole P or U, no old-C3 antecedent alpha, no canonical P conclusion, and no new general label substitution rule.'}
with(OWN/'c3-cycle-p-outer-generation.json').open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({k:v for k,v in report.items()if k!='CALL_parameter_roles'},indent=2))