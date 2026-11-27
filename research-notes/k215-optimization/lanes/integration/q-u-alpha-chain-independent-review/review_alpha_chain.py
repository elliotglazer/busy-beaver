"""Independent source and native/linked audit of the exact four-step U alpha chain."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
START=time.monotonic();W=Path(__file__).resolve().parents[3];H=Path(__file__).resolve().parent
E='lanes/equality-seed/full-q-n-calculus/';K='lanes/k-schema/viable-alternative/';M='lanes/logical-basis/bb195-metatheory/'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
PINS={
 'candidate':('lanes/integration/q-u-alpha-chain-complete/native-u-alpha-chain-complete-linked-certificate.json','22d6f03a52a74a8312dbdb6ebf221eed7bc968c60e6535c4e0c15a1409cf4a48'),
 'canonical':(K+'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'),
 'old_witness':(K+'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'),
 'Hproof':(K+'native-whole-c2-u-forward-linked-certificate.json','2b7f0c3c760222d6590cca99f8284b8f69859f609d588a74e342407a16c094bf'),
 'specialization':(E+'native-whole-c2-u-specialization22-to27-linked-certificate.json','aad3dff012c6e2880ed106a918fa395ba8803a1b587e8118b1d8851fae1213e6'),
 'fields':(E+'native-canonical-u-four-domain-arrows-certificate.json','d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148'),
 'ops':(K+'native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'),
 'checker':(M+'check-native-library-q218.py','b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'),
 'native_reader':(E+'review_native_implication_transport.py','e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'),
 'native_base':(M+'native-r-only-library-q218.json','3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'),
 'source_audit':(K+'q218-logical-delta-audit.json','a2583eccf6b374f3a90bdde22216e2d537fa88e3efe3bd3b72fb30829b8fcc29'),
 'source_review_read_only':('lanes/integration/q-u-alpha-chain-audit/review_u_alpha_chain_v2.py','76f22996efbb7cd22c3c2f8fc78b2ed2575f096ecdea36d1b2557cc3cea16cb5')}
LINKS=[
 ('outer24-to29','1fcfc2ada557f5d56bec1204ce456082670a190e44a27f5f0119ec37d6952591',14,4191,['d3d17c7748933f34cbed8756c28ce07b124c924495e6d7ccbfea932ec90d7180','126466fdc51576f14951d80dab4b50b1366ce7986590e909c55c2046fbb5d78d','b57aa4f1c00bbca6d3e83f67650fdca3250b5827a489b2400bae183fe141cb91']),
 ('support25-to30','a653e27d06afca389297f96bb0c46c82e137c77011590fc69530612f8c4a0b39',21,2946,['ad6afe5f68d68c1ceb5b908566fd0a3ea686f5ce77738204213b9f1a91359eee','e5869d297597c68e5872e9cf914be2364a711d5ae3a5b2a68009ac4ec3841ae3','e29684087f24398e6200675f13e628557d1be35e46f459286ead10ea0a2d76c5']),
 ('exist26-to31','234f572a69a89c2bd389bbc6c64834cfdd6dfbc5119cb3b8098a46778118a1f5',38,3103,['40d8cd97e4c7b5ecd02ecda15a55a95d48bc31f7bd30a3b27dc176618cab916c','23db739f31a1683ab3715ec5097cd95ea592fbb428ed445ba39e0cbba11d2be3','f103510308f3db18f39440adaf65f5195ef6ca87dab3dcc8a58fd68edc587898']),
 ('existsupport4097-to32','ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7',53,3197,['b615f55e2e932e23e2e19fac656129e572ae13c1ca5e98d354b74492f07441d6','91d6aec1465a5f13c2c68340d722a4cf059b8cdd42bbdb27b4e646dc2e1c1b12','d5f13835cac7e34b473e957f9bef68557ff1067f1037d03974c21c35c71125b9'])]
for i,(name,pin,end,out,parents)in enumerate(LINKS):
 PINS['link'+str(i)]=(E+'native-canonical-u-'+name+'-linked-certificate.json',pin)
 for mode,p in zip(['transport','target','source'],parents):PINS[f'{i}_{mode}']=(E+'native-canonical-u-'+name+'-'+mode+'-certificate.json',p)
inputs={};docs={}
for k,(f,pin)in PINS.items():
 raw=(W/f).read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
 inputs[k]={'path':f,'sha256':pin,'bytes':len(raw)}
 if f.endswith('.json'):docs[k]=json.loads(raw);assert len(docs[k].get('terms',[]))<50000;inputs[k]['terms']=len(docs[k].get('terms',[]))
ts=[];pool={}
def mk(*t):
 if t not in pool:pool[t]=len(ts);ts.append(t)
 return pool[t]
def num(x):return mk('NUM',x)
F=num(1)
def I(a,b):return mk('I',a,b)
def Q(v,b):return mk('Q',num(v),b)
def neg(a):return I(a,F)
def AND(a,b):return neg(I(a,neg(b)))
def EX(v,b):return neg(Q(v,neg(b)))
def reader(c):
 @lru_cache(None)
 def get(j):
  assert type(j)is int and 0<=j<len(c['terms']);t=c['terms'][j]
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0;return num(t[1])
  assert t[0]in('I','Q','R','E')and len(t)==3 and all(type(k)is int and 0<=k<j for k in t[1:]);return mk(t[0],get(t[1]),get(t[2]))
 return get
read={k:reader(c)for k,c in docs.items()if 'terms'in c}
def pair(j,tag='I'):t=ts[j];assert t[0]==tag;return t[1:]
def both(j):a,f=pair(j);assert f==F;a,b=pair(a);b,f=pair(b);assert f==F;return a,b
def ad(j,v):w,b=pair(j,'Q');assert w==num(v);return pair(b)
def ex(j,v):q,f=pair(j);assert f==F;w,b=pair(q,'Q');assert w==num(v);b,f=pair(b);assert f==F;return b
@lru_cache(None)
def free(j):
 t=ts[j]
 if t[0]=='NUM':assert j==F;return frozenset()
 if t[0]in('R','E'):return frozenset(ts[x][1]for x in t[1:])
 if t[0]=='I':return free(t[1])|free(t[2])
 return free(t[2])-{ts[t[1]][1]}
@lru_cache(None)
def labels(j):
 t=ts[j]
 if t[0]=='NUM':return frozenset()
 if t[0]in('R','E'):return frozenset(ts[x][1]for x in t[1:])
 if t[0]=='I':return labels(t[1])|labels(t[2])
 return labels(t[2])|{ts[t[1]][1]}
captures=[]
@lru_cache(None)
def subst(j,a,b):
 if a==b or a not in free(j):return j
 t=ts[j]
 if t[0]in('R','E'):return mk(t[0],*[num(b if ts[v][1]==a else ts[v][1])for v in t[1:]])
 if t[0]=='I':return I(subst(t[1],a,b),subst(t[2],a,b))
 v=ts[t[1]][1];body=t[2];assert v!=a
 if v==b:
  z=1+max(labels(body)|{a,b});captures.append([a,b,v,z]);body=subst(body,v,z);v=z
 return Q(v,subst(body,a,b))
# Recover the exact canonical C2 U from its full witness occurrence.
x=docs['canonical'];j=read['canonical'](x['roots']['X0Constant_X17'])
assert x['roots']['X0Constant_X17']==13472
for v in[19,20,21]:_,j=ad(j,v)
for _ in range(5):_,j=pair(j)
_,j=both(ex(j,22));_,j=both(ex(j,23));_,j=both(j);_,j=both(j);nu,_=both(j)
assert nu==read['canonical'](13199)and nu!=read['canonical'](9325)
oldroot=next(t for t in docs['old_witness']['templates']if t['name']=='c2Coordinates_emptySourceHasTypedUConstantMapWitnessFixed')
_,j=pair(read['old_witness'](oldroot['output']));_,j=both(ex(j,22));payload,_=both(ex(j,23));_,j=both(payload);_,j=both(j);_,j=both(j);ou,_=both(j)
assert ou==read['old_witness'](18676)
H0=I(ou,nu);assert H0==read['Hproof'](docs['Hproof']['output'])and free(H0)=={1,22}
H27=subst(H0,22,27);assert captures==[[22,27,27,4097]]
assert read['specialization'](docs['specialization']['output'])==I(Q(22,H0),H27)
_,U0=pair(H27);assert U0==subst(nu,22,27)
a0=pair(U0,'Q')[1];assert pair(U0,'Q')[0]==num(24);n=len(captures);b0=subst(a0,24,29);U1=Q(29,b0)
assert captures[n:]==[[24,29,29,4097],[24,29,29,4097]]
dr,j=ad(U1,29);a1=pair(j,'Q')[1];assert pair(j,'Q')[0]==num(25);n=len(captures);b1=subst(a1,25,30);U2=Q(29,I(dr,Q(30,b1)));assert len(captures)==n
_,j=ad(U2,29);ds,j=ad(j,30);wi,j=pair(j);pi,oldex=pair(j);a2=neg(ex(oldex,26));n=len(captures);b2=subst(a2,26,31);U3=Q(29,I(dr,Q(30,I(ds,I(wi,I(pi,neg(Q(31,b2))))))));assert captures[n:]==[[26,31,31,4097]]
_,j=ad(U3,29);_,j=ad(j,30);_,j=pair(j);_,j=pair(j);dg,supp=both(ex(j,31));a3=neg(ex(supp,4097));n=len(captures);b3=subst(a3,4097,32);U4=Q(29,I(dr,Q(30,I(ds,I(wi,I(pi,EX(31,AND(dg,neg(Q(32,b3))))))))));assert len(captures)==n
chain=[U0,U1,U2,U3,U4];captured_steps=copy.deepcopy(captures);assert all(free(u)=={1,27}for u in chain)
assert U4!=read['canonical'](9325)
def fields(u):
 a,u=ad(u,29);b,u=ad(u,30);c,u=pair(u);d,u=pair(u);e,u=both(ex(u,31));f,u=both(ex(u,32));g,u=both(u);h,i=both(u);return[a,b,c,d,e,f,g,h,i]
assert fields(U4)==[read['fields'](j)for j in docs['fields']['definitions']['old_fields']]
# Fix every legacy path, selector, native parent pin and expected formula.
link_parents={};expected_native={};expected_legacy={}
for i,(name,pin,end,out,parents)in enumerate(LINKS):
 key='link'+str(i);c=docs[key];r=read[key];assert c['format']=='exact-canonical-u-'+name+'-linked-v1'
 assert 'export'not in c and 'parent_files'not in c
 assert c['endpoint']==end and c['output']==out and len(c['proof'])==end+1
 assert r(out)==I(chain[i],chain[i+1])
 before,after=('OriginalSpecializedCanonicalU','Outer29IntermediateU')if i==0 else('InputWholeU','OutputWholeU')
 assert r(c['definitions'][before])==chain[i]and r(c['definitions'][after])==chain[i+1]
 expected_legacy[key]={'endpoint':end,'output':out}
 link_parents[key]={mode:f'{i}_{mode}'for mode in['transport','target','source']};link_parents[key]['ops']='ops'
 assert c['parent_pins']=={mode:PINS[k][1]for mode,k in link_parents[key].items()}
 A,B=[(a0,b0),(a1,b1),(a2,b2),(a3,b3)][i];v,z=[(24,29),(25,30),(26,31),(4097,32)][i]
 en={'transport':I(mk('E',num(z),num(v)),I(A,B)),'target':I(B,Q(v,B)),'source':I(A,Q(z,A))}if i<2 else{'transport':I(mk('E',num(v),num(z)),I(B,A)),'target':I(A,Q(z,A)),'source':I(B,Q(v,B))}
 for mode in en:
  k=f'{i}_{mode}';c=docs[k];root=c['templates'][-1]
  assert c['templates'][:97]==docs['ops']['templates']and c['terms'][:len(docs['ops']['terms'])]==docs['ops']['terms']and len(c['templates'])==98
  assert root['parameters']==root['guards']==[]and read[k](root['output'])==en[mode]
  assert all(c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]for a,b in root['disequalities'])
  expected_native[k]=root['name']
link_parents['candidate']={k:'link'+str(i)for i,k in enumerate(['outer','support','graph','exist_support'])};link_parents['candidate']['ops']='ops'
EXPECTED_DEFS={f'U{i}':u for i,u in enumerate(chain)}|{'OriginalCanonicalC2U13199':nu,'CaptureSafeH27':H27,'CanonicalC1U9325':read['canonical'](9325)}
def check_candidate_source(c):
 r=reader(c);assert c['format']=='complete-canonical-u-alpha-chain-linked-v1'and c['export']=='specializedCanonicalUToAlignedIntermediate'
 assert c['parent_pins']=={k:PINS[v][1]for k,v in link_parents['candidate'].items()}and c['parent_files']=={k:PINS[v][0]for k,v in link_parents['candidate'].items()}
 assert {k:r(v)for k,v in c['definitions'].items()}==EXPECTED_DEFS
 assert r(c['output'])==I(U0,U4)and c['endpoint']==12 and len(c['proof'])==13
 for path,pin in c['source_pins'].items():assert (path,pin)in PINS.values()
check_candidate_source(docs['candidate'])
assert time.monotonic()-START<15
# Independent native semantics: only inspected setup is loaded, not producer code.
setup=[];checker=W/PINS['checker'][0]
for st in ast.parse(checker.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 setup.append(st)
ns={'__file__':str(checker)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(checker),'exec'),ns);native_replay=ns['ns']['replay']
proved={};native_metrics={};linked_metrics={};literal_guards=[]
for k in ['ops']+list(expected_native):
 c=docs[k];assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd';tick=time.monotonic();done,sz,dp,ct=native_replay(c);assert not ct.get('CODE_ALIAS_R00',0);proved[k]=done
 m={'templates':len(done),'all_rows':sum(len(t['proof'])for t in c['templates']),'seconds':time.monotonic()-tick}
 if k!='ops':
  root=done[expected_native[k]];seen=set();todo=[(root['name'],root['endpoint'])]
  while todo:
   name,j=todo.pop()
   if(name,j)in seen:continue
   seen.add((name,j));row=done[name]['proof'][j];kind,args=row['rule'],row['args']
   if kind=='CALL':todo.append((args[0],done[args[0]]['endpoint']))
   elif kind=='MP':todo.extend((name,z)for z in args)
   elif kind=='GEN':todo.append((name,args[1]))
   else:assert kind in['R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218']
  assert {j for n,j in seen if n==root['name']}==set(range(len(root['proof'])))
  m.update(root=root['name'],root_rows=len(root['proof']),reachable_rows=len(seen),literal_guard_count=len(root['disequalities']))
 native_metrics[k]=m
 assert time.monotonic()-START<22
@lru_cache(None)
def native_call(k,name,args):
 c=docs[k];s=proved[k][name];assert not s['guards']and len(args)==len(s['parameters']);env=dict(zip(s['parameters'],args))
 @lru_cache(None)
 def at(j):
  if j in env:return env[j]
  t=c['terms'][j];return num(t[1])if t[0]=='NUM'else mk(t[0],at(t[1]),at(t[2]))
 for a,b in s['disequalities']:
  aa,bb=ts[at(a)],ts[at(b)];assert aa[0]==bb[0]=='NUM'and aa[1]!=bb[1];literal_guards.append([k,name,aa[1],bb[1]])
 return at(s['output'])
linked={}
def replay_link(k,c):
 if k=='candidate':check_candidate_source(c)
 else:
  i=int(k[-1]);name,pin,end,out,parents=LINKS[i]
  assert c['format']=='exact-canonical-u-'+name+'-linked-v1'and c['endpoint']==end and c['output']==out
  assert c['parent_pins']=={p:PINS[t][1]for p,t in link_parents[k].items()}
 r=reader(c);v=[];deps=[];calls={};glabels=[]
 for j,row in enumerate(c['proof']):
  kind,args=row['rule'],row['args']
  if kind=='CALL':
   key=row['parent'];supplier=link_parents[k][key];selector=row['export'];actual=tuple(r(z)for z in args)
   assert c['parent_pins'][key]==PINS[supplier][1]
   if supplier.startswith('link'):
    assert actual==()and selector==expected_legacy[supplier];result=linked[supplier]
   else:
    assert isinstance(selector,str)
    if supplier!='ops':assert selector==expected_native[supplier]
    result=native_call(supplier,selector,actual)
   deps.append([]);calls[j]=supplier
  elif kind=='MP':
   assert len(args)==2 and all(type(z)is int and 0<=z<j for z in args);a,result=pair(v[args[0]]);assert a==v[args[1]];deps.append(args)
  else:
   assert kind=='GEN'and len(args)==2;label,prior=args;assert type(prior)is int and 0<=prior<j and ts[r(label)][0]=='NUM';result=mk('Q',r(label),v[prior]);deps.append([prior]);glabels.append(ts[r(label)][1])
  assert result==r(row['formula']),(k,j,kind);v.append(result)
 assert c['endpoint']==len(v)-1 and v[-1]==r(c['output'])
 want=I(U0,U4)if k=='candidate'else I(chain[int(k[-1])],chain[int(k[-1])+1]);assert v[-1]==want
 seen=set();todo=[c['endpoint']]
 while todo:
  j=todo.pop()
  if j not in seen:seen.add(j);todo.extend(deps[j])
 assert seen==set(range(len(v)))and {calls[j]for j in seen if j in calls}==set(link_parents[k].values())
 return v[-1],{'rows':len(v),'reachable_rows':len(seen),'used_suppliers':sorted(set(calls.values())),'GEN_labels':glabels}
for k in ['link0','link1','link2','link3','candidate']:linked[k],linked_metrics[k]=replay_link(k,docs[k])
assert sum(v['rows']for v in linked_metrics.values())==143
positive_guards=len(literal_guards);negative=[]
def reject(label,fn):
 try:fn()
 except(AssertionError,KeyError,TypeError,IndexError,ValueError):negative.append(label)
 else:raise AssertionError('invalid alpha proof accepted: '+label)
def corrupt_top(label,edit):
 c=copy.deepcopy(docs['candidate']);edit(c);reject(label,lambda:replay_link('candidate',c))
for i in range(4):
 corrupt_top('bad selector stage'+str(i),lambda c,i=i:c['proof'][i]['export'].__setitem__('output',0))
 corrupt_top('missing stage'+str(i),lambda c,i=i:c['proof'][i].__setitem__('rule','ASSUME_ALPHA'))
for k in['link0','link1','link2','link3']:
 c=copy.deepcopy(docs[k]);c['proof'][0]['rule']='IMPORT';reject(k+' unknown rule',lambda:replay_link(k,c))
corrupt_top('wrong parent path',lambda c:c['parent_files'].__setitem__('outer',PINS['link1'][0]))
corrupt_top('wrong parent pin',lambda c:c['parent_pins'].__setitem__('graph','0'*64))
corrupt_top('premature canonical endpoint',lambda c:c.__setitem__('output',c['definitions']['CanonicalC1U9325']))
corrupt_top('initial U treated as unconditional',lambda c:c.__setitem__('output',c['definitions']['U0']))
corrupt_top('reversed MP',lambda c:c['proof'][5]['args'].reverse())
for i in range(4):
 c=copy.deepcopy(docs[f'{i}_transport']);c['templates'][-1]['disequalities']=[];reject('missing native guards stage'+str(i),lambda:native_replay(c))
# Capture-sensitive change is not invertible by a blind reverse renaming.
assert subst(b2,31,26)!=a2
for k,(path,pin)in PINS.items():assert sha(W/path)==pin
elapsed=time.monotonic()-START;assert elapsed<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_ALPHA_CHAIN_SOURCE_NATIVE_LINKED_PASS','certificate_sha256':PINS['candidate'][1],'reviewer_sha256':sha(Path(__file__)),'inputs':inputs,'source_reconstructed_without_producer_import':True,'initial':'S(raw canonical C2 U13199,22,27)','final':'aligned intermediate OutputWholeU of ed38b035...','canonical_C1_U9325_reached':False,'free_labels':[1,27],'lexical_capture_events':captured_steps,'native_libraries':len(proved),'native_metrics':native_metrics,'linked_metrics':linked_metrics,'all_linked_rows':143,'all_linked_rows_reachable':True,'positive_native_guard_instantiations':positive_guards,'negative_controls':negative,'source_working_terms':len(ts),'seconds':elapsed,'scope':'Four exact alpha transports and their paid composition only. Old H and specialization were inspected as source interfaces but not replayed; no unconditional U, canonical C1 U, P closure, machine or kernel claim.'}
(H/'independent-review.json').open('x',encoding='utf-8').write(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k not in['inputs','native_metrics','linked_metrics']},indent=2))
