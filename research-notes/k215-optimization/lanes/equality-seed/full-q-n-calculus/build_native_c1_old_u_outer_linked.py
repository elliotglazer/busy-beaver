"""Exact C1 four-binder U link and source-only C2 reuse comparison."""
from pathlib import Path
from functools import lru_cache
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';QW=W/'lanes/q-machine/viable-alternative';start=time.monotonic()
PINS={'s':'43143f98e37871c082a944a5f030550f6629d80268d5bfefb44affea8f4877ac','t':'841111fbb3eda0f9656697027cf99be2dd28b001bcccaf99e2d03c3399d3473b','adapter':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}
PATHS={'s':H/'native-c1-old-u-s-outer-alpha-certificate.json','t':H/'native-c1-old-u-t-outer-alpha-certificate.json','adapter':K/'native-neighborhood-probe-change-certificate.json'}
EXPS={'s':'c1OldUToSAlignedOldU','t':'c1SAlignedOldUToFourAlignedOldU','adapter':'composition'}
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
 if z not in ix:assert len(terms)<50000;ix[z]=len(terms);terms.append(list(z))
 return ix[z]
def import_term(c,root,params=()):
 mapping=dict(params);ts=c['terms']
 @lru_cache(None)
 def go(i):
  if i in mapping:return mapping[i]
  z=ts[i]
  return mk(*z)if z[0]in('NUM','VAR')else mk(z[0],go(z[1]),go(z[2]))
 return go(root)
I=lambda a,b:mk('I',a,b);N=lambda n:mk('NUM',n);F=N(1)
def imp(j):assert terms[j][0]=='I';return terms[j][1:]
def both(j):a,f=imp(j);assert f==F;a,nb=imp(a);b,f=imp(nb);assert f==F;return a,b
def allD(j,z):t=terms[j];assert t[0]=='Q'and terms[t[1]]==['NUM',z];return imp(t[2])
def ex(j,z):q,f=imp(j);assert f==F;t=terms[q];assert t[0]=='Q'and terms[t[1]]==['NUM',z];b,f=imp(t[2]);assert f==F;return b
def exD(j,z):return both(ex(j,z))
@lru_cache(None)
def fv(a):
 t=terms[a]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]=='R':return frozenset(terms[x][1]for x in t[1:])
 if t[0]=='I':return fv(t[1])|fv(t[2])
 assert t[0]=='Q';return fv(t[2])-{terms[t[1]][1]}
@lru_cache(None)
def labs(a):
 t=terms[a]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]=='R':return frozenset(terms[x][1]for x in t[1:])
 if t[0]=='I':return labs(t[1])|labs(t[2])
 assert t[0]=='Q';return labs(t[2])|{terms[t[1]][1]}
@lru_cache(None)
def sub(a,x,y):
 if x not in fv(a):return a
 t=terms[a]
 if t[0]=='R':return mk('R',*(N(y)if terms[v]==['NUM',x]else v for v in t[1:]))
 if t[0]=='I':return I(sub(t[1],x,y),sub(t[2],x,y))
 assert t[0]=='Q';z=terms[t[1]][1];body=t[2];assert z!=x
 if z==y:
  fresh=1+max(labs(body)|{x,y});body=sub(body,z,fresh);z=fresh
 return mk('Q',N(z),sub(body,x,y))
@lru_cache(None)
def count_binders(a,x):
 t=terms[a]
 if t[0]in('NUM','R'):return 0
 if t[0]=='I':return count_binders(t[1],x)+count_binders(t[2],x)
 return (terms[t[1]]==['NUM',x])+count_binders(t[2],x)
def alpha(a,x,y):
 t=terms[a]
 if t[0]in('NUM','R'):return a
 if t[0]=='I':return I(alpha(t[1],x,y),alpha(t[2],x,y))
 assert t[0]=='Q'
 if terms[t[1]]==['NUM',x]:assert y not in fv(t[2])-{x};return mk('Q',N(y),sub(t[2],x,y))
 return mk('Q',t[1],alpha(t[2],x,y))
def ufields(j,vs):
 a,b,c,d=vs;da,j=allD(j,a);db,j=allD(j,b);ws,j=imp(j);ps,j=imp(j);dc,j=exD(j,c);dd,j=exD(j,d);wt,j=both(j);pt,union=both(j);return [da,db,ws,ps,dc,dd,wt,pt,union]
S=parents['s'];T=parents['t'];A=import_term(S,S['definitions']['Input']);B=import_term(S,S['definitions']['Output']);assert B==import_term(T,T['definitions']['Input']);C=import_term(T,T['definitions']['Output'])
WIT='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86';SRC='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
w=load(K/'native-c1-whole-witness-coordinate-certificate.json',WIT);src=load(K/'x0-full-definition-block-v1.json',SRC)
# Recover the actual old U from the same Ex27/Ex28 supplied witness, not an isolated definition ID.
root=next(s for s in w['templates']if s['name']==w['roots'][0]);_,row=imp(import_term(w,root['output']));_,support=both(ex(row,27));pu,rest=both(ex(support,28));_,pu=both(pu);_,pu=both(pu);oldP,pu=both(pu);oldU,_=both(pu)
assert oldP==import_term(w,7415)and oldU==A==import_term(w,18676)
# Recover the canonical U occurrence from all eight actual current-U outer binders.
j=import_term(src,src['roots']['X0Composition_X17'])
for z in (19,20,21,22,23,24,25,26):
 _,j=allD(j,z)
 if z in (20,22):
  for _ in range(4):_,j=imp(j)
 elif z in (24,26):
  for _ in range(3):_,j=imp(j)
_,j=imp(j);_,j=exD(j,27);_,j=exD(j,28);_,j=both(j);canonicalP,j=both(j);canonicalU,_=both(j)
assert canonicalP==import_term(src,7079)and canonicalU==import_term(src,9325)
cur=A;stages=[]
for x,y in ((40,29),(41,30),(42,31),(43,32)):
 assert count_binders(cur,x)==1;cur=alpha(cur,x,y);stages.append(cur)
assert stages[1]==B and stages[3]==C;assert fv(A)==fv(B)==fv(C)==fv(canonicalU)=={1,27}
old_fields=ufields(A,(40,41,42,43));aligned=ufields(C,(29,30,31,32));actual=ufields(canonicalU,(29,30,31,32))
assert aligned[3]==sub(old_fields[3],40,29)and aligned[7]==sub(old_fields[7],42,31)
# Recover exact source field IDs without traversing unrelated X0 clauses.
st=src['terms'];sf=st.index(['NUM',1])
def simp(j):assert st[j][0]=='I';return st[j][1:]
def sboth(j):a,f=simp(j);assert f==sf;a,nb=simp(a);b,f=simp(nb);assert f==sf;return a,b
def sall(j,z):t=st[j];assert t[0]=='Q'and st[t[1]]==['NUM',z];return simp(t[2])
def sex(j,z):q,f=simp(j);assert f==sf;t=st[q];assert t[0]=='Q'and st[t[1]]==['NUM',z];b,f=simp(t[2]);assert f==sf;return sboth(b)
da,j=sall(9325,29);dbb,j=sall(j,30);ws,j=simp(j);ps,j=simp(j);dc,j=sex(j,31);dd,j=sex(j,32);wt,j=sboth(j);pt,union=sboth(j)
actual_ids=[da,dbb,ws,ps,dc,dd,wt,pt,union]
assert actual==[import_term(src,j)for j in actual_ids]
sc=next(s for s in parents['adapter']['templates']if s['name']=='composition');comp=import_term(parents['adapter'],sc['output'],tuple(zip(sc['parameters'],[A,B,C])));assert comp==I(I(A,B),I(I(B,C),I(A,C)))
rows=[{'rule':'CALL','parent':'adapter','export':'composition','args':[A,B,C],'formula':comp},{'rule':'CALL','parent':'s','export':EXPS['s'],'args':[],'formula':I(A,B)},{'rule':'MP','args':[0,1],'formula':I(I(B,C),I(A,C))},{'rule':'CALL','parent':'t','export':EXPS['t'],'args':[],'formula':I(B,C)},{'rule':'MP','args':[2,3],'formula':I(A,C)}]
# This comparison is syntax only. It is not imported into the proof below.
C2OUT='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535'
c2=load(QW/'native-old-u-four-outer-linked-certificate.json',C2OUT)
db_index={}
def dbnode(*v):
 if v not in db_index:db_index[v]=len(db_index)
 return db_index[v]
@lru_cache(None)
def db(a,context=()):
 t=terms[a]
 if t[0]=='NUM':assert t[1]==1;return dbnode('F')
 if t[0]=='R':
  def var(j):
   z=terms[j][1]
   return ('B',context.index(z))if z in context else('V',z)
  return dbnode('R',var(t[1]),var(t[2]))
 if t[0]=='I':return dbnode('I',db(t[1],context),db(t[2],context))
 assert t[0]=='Q';return dbnode('Q',db(t[2],(terms[t[1]][1],)+context))
comparison=[]
for name,c2old,c2actual,x,y,c1old,c1actual in [('PS',c2['definitions']['AlignedOldPS'],12236,24,29,aligned[3],actual[3]),('PT',c2['definitions']['AlignedOldPT'],13164,26,31,aligned[7],actual[7])]:
 old2=import_term(c2,c2old);act2=import_term(src,c2actual);old2s=sub(old2,x,y);act2s=sub(act2,x,y)
 row={'field':name,'C2_free_coordinate':x,'C1_free_coordinate':y,'old_literal_after_capture_safe_free_substitution':old2s==c1old,'actual_literal_after_capture_safe_free_substitution':act2s==c1actual,'old_binding_incidence_equal':db(old2s)==db(c1old),'actual_binding_incidence_equal':db(act2s)==db(c1actual),'free_variables':sorted(fv(c1old)),'native_transport_constructed':False}
 assert row['old_binding_incidence_equal']and row['actual_binding_incidence_equal'];comparison.append(row)
cert={'format':'concrete-c1-old-u-four-outer-linked-native-dag-v1','terms':terms,'parent_pins':PINS,'exports':EXPS,'proof':rows,'endpoint':4,'output':I(A,C),'definitions':{'OriginalOldU18676':A,'SAlignedOldU':B,'FourAlignedOldU':C,'CanonicalU9325':canonicalU,'AlignedOldPS':aligned[3],'AlignedOldPT':aligned[7],'AlignedOldWellS':aligned[2],'AlignedOldWellT':aligned[6],'AlignedOldUnion':aligned[8]},'old_witness_sha256':WIT,'canonical_source_sha256':SRC,'meaning':'Five native CALL/MP rows compose two replayed closed C1 outer-U alpha parents. Exact actual witness U retained. All old P/Well/Union layouts remain. No canonical U theorem, free-coordinate rule, flattened tree, or kernel claim.'}
def check(c):
 assert c['parent_pins']==PINS and c['exports']==EXPS and c['terms']==terms and c['output']==I(A,C);proved=[]
 for i,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   pc=parents[r['parent']];s=next(s for s in pc['templates']if s['name']==r['export']);assert s['name']==EXPS[r['parent']];assert len(r['args'])==len(s['parameters']);wanted=import_term(pc,s['output'],tuple(zip(s['parameters'],r['args'])))
  else:
   assert r['rule']=='MP';p,q=r['args'];assert 0<=p<i and 0<=q<i;left,wanted=imp(proved[p]);assert left==proved[q]
  assert r['formula']==wanted;proved.append(wanted)
 assert c['endpoint']==len(proved)-1 and proved[c['endpoint']]==c['output']
check(cert);negative=[]
for mode in('wrong_parent_pin','self_parent','receipt_import','wrong_middle','wrong_adapter','future_mp','reversed_mp','new_rule','wrong_endpoint'):
 bad=copy.deepcopy(cert)
 if mode=='wrong_parent_pin':bad['parent_pins']['s']='0'*64
 elif mode=='self_parent':bad['proof'][1]['parent']='self'
 elif mode=='receipt_import':bad['proof'][3]['export']='accepted_receipt'
 elif mode=='wrong_middle':bad['proof'][1]['formula']=I(A,C)
 elif mode=='wrong_adapter':bad['proof'][0]['args'][1]=A
 elif mode=='future_mp':bad['proof'][2]['args'][1]=4
 elif mode=='reversed_mp':bad['proof'][4]['args'].reverse()
 elif mode=='new_rule':bad['proof'][1]['rule']='SUBST'
 else:bad['output']=I(A,canonicalU)
 try:check(bad)
 except(AssertionError,KeyError,IndexError,StopIteration):negative.append(mode)
 else:raise AssertionError(mode)
assert time.monotonic()-start<25
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
with(H/'native-c1-old-u-four-outer-linked-certificate.json').open('xb')as f:f.write(raw)
report={'status':'LINKED_NATIVE_AND_SOURCE_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'rows':5,'parent_results':parent_results,'source_exact':True,'same_witness_row':27,'outer_steps':[[40,29],[41,30],[42,31],[43,32]],'actual_field_ids_order_Ds_Dss_Ws_PS_Dt_Dts_Wt_PT_Union':actual_ids,'source_comparison_only':comparison,'negative_controls':negative,'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'definitions':cert['definitions']}
with(H/'native-c1-old-u-four-outer-linked-generation.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
