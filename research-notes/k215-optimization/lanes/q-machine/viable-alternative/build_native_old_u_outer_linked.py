"""Five-row native composition of the two bounded outer-alpha proofs."""
from pathlib import Path
from functools import lru_cache
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';start=time.monotonic()
PINS={'s':'e54ad302713aedd862df1ddcc2e6a34365724cf6b129d495fab1f8bee7e31b1c','t':'1007588ba606cd86aceea3fb5c720af38d7d27a1481d84077001f3dea545db55','adapter':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}
PATHS={'s':H/'native-old-u-s-outer-alpha-certificate.json','t':H/'native-old-u-t-outer-alpha-certificate.json','adapter':K/'native-neighborhood-probe-change-certificate.json'}
EXPS={'s':'oldU22ToSAlignedOldU22','t':'sAlignedOldU22ToOuterAlignedOldU22','adapter':'composition'}
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576;assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
parents={k:load(PATHS[k],h)for k,h in PINS.items()}
for k in ('s','t'):
 assert parents[k]['terms'][:len(parents['adapter']['terms'])]==parents['adapter']['terms'];assert parents[k]['templates'][:97]==parents['adapter']['templates']
reader=M/'check-native-library-q218.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';rb=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 rb.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
parent_results={}
for k,c in parents.items():
 done,sizes,depths,counts=replay(c);sc=next(z for z in c['templates']if z['name']==EXPS[k]);assert not sc['guards'];assert all(c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]for a,b in sc['disequalities']);assert not counts.get('CODE_ALIAS_R00',0)
 parent_results[k]={'templates':len(done),'rows':len(sc['proof']),'guards':len(sc['disequalities']),'tree_nodes':sizes[EXPS[k]],'tree_depth':depths[EXPS[k]]}
terms=[];ix={}
def mk(*z):
 if z not in ix:ix[z]=len(terms);terms.append(list(z))
 return ix[z]
def import_term(c,root,params=()):
 mapping=dict(params);ts=c['terms']
 @lru_cache(None)
 def go(i):
  if i in mapping:return mapping[i]
  z=ts[i]
  return mk(*z)if z[0]in('NUM','VAR')else mk(z[0],go(z[1]),go(z[2]))
 return go(root)
S=parents['s'];T=parents['t'];A=import_term(S,S['definitions']['old_U18676']);B=import_term(S,S['definitions']['outer_aligned_old_U']);assert B==import_term(T,T['definitions']['s_aligned_old_U']);C=import_term(T,T['definitions']['outer_aligned_old_U'])
I=lambda a,b:mk('I',a,b)
old=load(K/'native-c2-whole-witness-coordinate-certificate.json','ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad');assert A==import_term(old,18676)
F=mk('NUM',1)
@lru_cache(None)
def fv(a):
 t=terms[a]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]=='R':return frozenset(terms[x][1]for x in t[1:])
 if t[0]=='I':return fv(t[1])|fv(t[2])
 assert t[0]=='Q';return fv(t[2])-{terms[t[1]][1]}
def sub(a,x,y):
 # No capture occurs for these particular four changes; reject if it would.
 if x not in fv(a):return a
 t=terms[a]
 if t[0]=='R':return mk('R',*(mk('NUM',y)if terms[v]==['NUM',x]else v for v in t[1:]))
 if t[0]=='I':return I(sub(t[1],x,y),sub(t[2],x,y))
 assert t[0]=='Q';z=terms[t[1]][1];assert z!=x and z!=y,('capture',x,y,z);return mk('Q',t[1],sub(t[2],x,y))
@lru_cache(None)
def binder_count(a,x):
 t=terms[a]
 if t[0]in('NUM','R'):return 0
 if t[0]=='I':return binder_count(t[1],x)+binder_count(t[2],x)
 return (terms[t[1]]==['NUM',x])+binder_count(t[2],x)
def alpha(a,x,y):
 t=terms[a]
 if t[0]in('NUM','R'):return a
 if t[0]=='I':return I(alpha(t[1],x,y),alpha(t[2],x,y))
 assert t[0]=='Q'
 if terms[t[1]]==['NUM',x]:assert y not in fv(t[2])-{x};return mk('Q',mk('NUM',y),sub(t[2],x,y))
 return mk('Q',t[1],alpha(t[2],x,y))
cur=A;stages=[]
for x,y in[(40,24),(41,25),(42,26),(43,27)]:
 assert binder_count(cur,x)==1;cur=alpha(cur,x,y);stages.append(cur)
assert stages[1]==B and stages[3]==C;assert fv(A)==fv(B)==fv(C)=={1,22}
def imp(j):assert terms[j][0]=='I';return terms[j][1:]
def both(j):p,f=imp(j);assert f==F;a,n=imp(p);b,f=imp(n);assert f==F;return a,b
def allD(j,z):t=terms[j];assert t[0]=='Q'and terms[t[1]]==['NUM',z];return imp(t[2])
def exD(j,z):q,f=imp(j);assert f==F;t=terms[q];assert t[0]=='Q'and terms[t[1]]==['NUM',z];b,f=imp(t[2]);assert f==F;return both(b)
_,j=allD(C,24);_,j=allD(j,25);wellS,j=imp(j);ps,j=imp(j);_,j=exD(j,26);_,j=exD(j,27);wellT,j=both(j);pt,union=both(j)
assert ps==sub(import_term(old,7436),40,24);assert pt==sub(import_term(old,7457),42,26)
U=load(H/'native-actual-c2-u-union-certificate.json','75a117a822fecf5063d569d8852a543e7ec47168a6458a2f68cc5a814a790e5a');assert union==import_term(U,U['definitions']['fixed_Union22_24_26'])
sc=next(s for s in parents['adapter']['templates']if s['name']=='composition');assert len(sc['parameters'])==3
comp=import_term(parents['adapter'],sc['output'],tuple(zip(sc['parameters'],[A,B,C])));assert comp==I(I(A,B),I(I(B,C),I(A,C)))
rows=[{'rule':'CALL','parent':'adapter','export':'composition','args':[A,B,C],'formula':comp},{'rule':'CALL','parent':'s','export':EXPS['s'],'args':[],'formula':I(A,B)},{'rule':'MP','args':[0,1],'formula':I(I(B,C),I(A,C))},{'rule':'CALL','parent':'t','export':EXPS['t'],'args':[],'formula':I(B,C)},{'rule':'MP','args':[2,3],'formula':I(A,C)}]
cert={'format':'concrete-old-u-outer-linked-native-dag-v1','terms':terms,'parent_pins':PINS,'exports':EXPS,'proof':rows,'endpoint':4,'output':I(A,C),'definitions':{'OldU18676':A,'SAlignedOldU':B,'OuterAlignedOldU':C,'AlignedOldPS':ps,'AlignedOldPT':pt,'AlignedOldUnion':union,'AlignedOldWellS':wellS,'AlignedOldWellT':wellT},'old_witness_sha256':'ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad','source_union_certificate_sha256':'75a117a822fecf5063d569d8852a543e7ec47168a6458a2f68cc5a814a790e5a','meaning':'Five native CALL/MP rows compose two replayed finite proofs of all four actual outer U binder alpha changes. Exact old P is retained. Linked proof only, no flat/kernel/U-to-actual-U claim.'}
def check(c):
 assert c['parent_pins']==PINS and c['exports']==EXPS;assert c['terms']==terms;assert c['output']==I(A,C);proved=[]
 for i,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   assert r['parent']in parents;pc=parents[r['parent']];s=next(s for s in pc['templates']if s['name']==r['export']);assert s['name']==EXPS[r['parent']];assert len(r['args'])==len(s['parameters']);wanted=import_term(pc,s['output'],tuple(zip(s['parameters'],r['args'])))
  else:
   assert r['rule']=='MP';p,q=r['args'];assert 0<=p<i and 0<=q<i;left,wanted=imp(proved[p]);assert left==proved[q]
  assert r['formula']==wanted;proved.append(wanted)
 assert c['endpoint']==len(proved)-1 and proved[c['endpoint']]==c['output']
check(cert);neg=[]
for mode in('wrong_hash','self_parent','missing_export','wrong_middle_formula','wrong_adapter_actual','future_MP','reversed_MP','new_axiom','wrong_output'):
 bad=copy.deepcopy(cert)
 if mode=='wrong_hash':bad['parent_pins']['s']='0'*64
 elif mode=='self_parent':bad['proof'][1]['parent']='self'
 elif mode=='missing_export':bad['proof'][3]['export']='receipt_only'
 elif mode=='wrong_middle_formula':bad['proof'][1]['formula']=I(A,C)
 elif mode=='wrong_adapter_actual':bad['proof'][0]['args'][1]=A
 elif mode=='future_MP':bad['proof'][2]['args'][1]=4
 elif mode=='reversed_MP':bad['proof'][4]['args'].reverse()
 elif mode=='new_axiom':bad['proof'][1]['rule']='AXIOM'
 else:bad['output']=C
 try:check(bad)
 except(AssertionError,KeyError,IndexError,StopIteration):neg.append(mode)
 else:raise AssertionError(mode)
for k,mode in[('s','delete_guard'),('t','open_HYP'),('s','cyclic_MP')]:
 bad=copy.deepcopy(parents[k]);s=bad['templates'][-1]
 if mode=='delete_guard':del s['disequalities'][0]
 elif mode=='open_HYP':s['proof'][0]['rule']='HYP'
 else:
  j=next(j for j,r in enumerate(s['proof'])if r['rule']=='MP');s['proof'][j]['args'][0]=j
 try:replay(bad)
 except(AssertionError,KeyError,IndexError):neg.append(k+'_'+mode)
 else:raise AssertionError(mode)
assert time.monotonic()-start<25
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
with(H/'native-old-u-four-outer-linked-certificate.json').open('xb')as f:f.write(raw)
report={'status':'LINKED_NATIVE_AND_SOURCE_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'rows':5,'parent_results':parent_results,'source_exact':True,'capture_avoiding_source_composition':[[40,24],[41,25],[42,26],[43,27]],'old_P_bodies_exact':True,'union_input_exact':True,'negative_controls':neg,'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'final_definitions':cert['definitions']}
with(H/'native-old-u-four-outer-linked-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
