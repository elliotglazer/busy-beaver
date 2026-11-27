"""Independent complete row and source audit of the concrete C1 reconstruction."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import json,hashlib,copy,ast,time
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';start=time.monotonic()
pins={'new':(K/'native-c1-whole-witness-coordinate-certificate.json','4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'),'old':(W/'review/q218-u-integration/native-empty-source-typed-u-composition-certificate.json','e9215ffe5323431d63b80a01915a2b6bc904a9f2ac8994e7d7a7feba66756bca'),'parent':(M/'native-r-only-library-q218.json','3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'),'x0':(K/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'),'reader':(M/'check-native-irreflexivity-r00.py','bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89')}
D={}
for k,(p,pin)in pins.items():
 raw=p.read_bytes();assert len(raw)<3*1048576;assert hashlib.sha256(raw).hexdigest()==pin
 if k!='reader':D[k]=json.loads(raw)
C,O,P,X=[D[k]for k in('new','old','parent','x0')]
assert C['parent_certificate_sha256']==pins['parent'][1] and C['source_witness_sha256']==pins['old'][1]
pairs=((11,17),(34,19),(12,21),(31,23),(32,25),(3,27),(14,28));sigma={}
for a,b in pairs:assert a not in sigma and b not in sigma;sigma.update({a:b,b:a})
assert sigma.get(0,0)==0 and sigma.get(1,1)==1 and all(sigma[sigma[x]]==x for x in sigma)
assert C['coordinate_transpositions']==[list(x)for x in pairs]
assert C['terms'][:len(P['terms'])]==P['terms']and C['templates'][:95]==P['templates']
assert {t[1]for t in P['terms']if t[0]=='NUM'}=={0,1}
idx={tuple(t):i for i,t in enumerate(C['terms'])};assert len(idx)==len(C['terms']);trans=[]
for j,t in enumerate(O['terms']):
 if t[0]=='NUM':key=('NUM',sigma.get(t[1],t[1]))
 elif t[0]=='VAR':key=tuple(t)
 else:assert t[0]in('I','Q','R','E')and 0<=t[1]<j and 0<=t[2]<j;key=(t[0],trans[t[1]],trans[t[2]])
 trans.append(idx[key])
assert trans[:len(P['terms'])]==list(range(len(P['terms'])))
generic={s['name']:s for s in P['templates']};namemap={s['name']:s['name']if s['name']in generic else'c1Coordinates_'+s['name']for s in O['templates']};expected=[];rowcount=0
for sc in O['templates']:
 if sc['name']in generic:assert sc==generic[sc['name']];continue
 z=copy.deepcopy(sc);z['name']=namemap[sc['name']]
 for key in('parameters',):z[key]=[trans[j]for j in sc[key]]
 for key in('guards','disequalities'):z[key]=[[trans[j]for j in v]for v in sc[key]]
 z['output']=trans[sc['output']]
 for r in z['proof']:
  r['formula']=trans[r['formula']];a=r['args'];k=r['rule']
  if k=='CALL':assert len(a)==3;r['args']=[namemap[a[0]],[trans[j]for j in a[1]],a[2]]
  elif k=='GEN':r['args']=[trans[a[0]],a[1]]
  elif k in('MP','CODE_ALIAS_R00'):pass
  elif k=='R8':r['args']=[*[trans[j]for j in a[:4]],a[4]]
  else:assert k in('H1','H2','H3','H4','H5','H6','SYM','GATE_Q218');r['args']=[trans[j]for j in a]
 expected.append(z);rowcount+=len(z['proof'])
assert len(expected)==49 and rowcount==27022 and C['templates'][95:]==expected
assert C['definitions']=={k:trans[v]for k,v in O['definitions'].items()}
assert C['descendant_name_map']=={a:b for a,b in namemap.items()if a!=b};assert C['roots']==[namemap[O['roots'][0]]]
# Independently reconstruct all source-facing first-order formulas in a shared DAG.
ts=[];pool={}
def mk(*t):
 if t not in pool:pool[t]=len(ts);ts.append(t)
 return pool[t]
def import_(c,i):
 @lru_cache(None)
 def go(j):
  z=c['terms'][j];return mk(*z)if z[0]in('NUM','VAR')else mk(z[0],go(z[1]),go(z[2]))
 return go(i)
N=lambda n:mk('NUM',n);F=N(1)
I=lambda a,b:mk('I',a,b);Q=lambda x,a:mk('Q',N(x),a);R=lambda x,y:mk('R',N(x),N(y))
Not=lambda a:I(a,F);And=lambda a,b:Not(I(a,Not(b)));Iff=lambda a,b:And(I(a,b),I(b,a));Ex=lambda x,a:Not(Q(x,Not(a)));Or=lambda a,b:I(Not(a),b)
Dold=lambda x:Q(2,I(R(1,2),R(x,2)));All=lambda x,a:Q(x,I(Dold(x),a));ExD=lambda x,a:Ex(x,And(Dold(x),a))
def Nb(x,y,p=100):return And(Q(p,Iff(R(x,p),R(y,p))),Q(p,Iff(R(p,x),R(p,y))))
def Sing(x,s):return All(10,Iff(R(s,10),Nb(10,x)))
def Double(x,y,s):return All(10,Iff(R(s,10),Or(Nb(10,x),Nb(10,y))))
def Pair(x,y,p):return ExD(8,ExD(9,And(Sing(x,8),And(Double(x,y,9),Double(8,9,p)))))
def App(row,x,y):return ExD(5,And(R(row,5),Pair(x,y,5)))
def Well(row,s):return All(5,All(6,All(7,I(And(R(row,5),Pair(6,7,5)),And(R(s,6),R(s,7))))))
def Fun(row,x,y):
 ran=All(6,All(7,I(App(row,6,7),And(App(x,6,6),App(y,7,7)))))
 unique=All(13,I(App(row,6,13),Nb(13,7)))
 total=All(6,I(App(x,6,6),ExD(7,And(App(row,6,7),unique))))
 return And(ran,total)
def Compose(g,f,h):return All(6,All(7,Iff(App(h,6,7),ExD(33,And(App(f,6,33),App(g,33,7))))))
def im(j):assert ts[j][0]=='I';return ts[j][1:]
def both(j):p,f=im(j);assert f==F;a,n=im(p);b,f=im(n);assert f==F;return a,b
def ex(j,z):q,f=im(j);assert f==F and ts[q][0]=='Q'and ts[ts[q][1]]==('NUM',z);b,f=im(ts[q][2]);assert f==F;return b
def ad(j,z):t=ts[j];assert t[0]=='Q'and ts[t[1]]==('NUM',z);return im(t[2])
@lru_cache(None)
def fv(j):
 t=ts[j]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]=='R':return frozenset(ts[v][1]for v in t[1:])
 if t[0]=='I':return fv(t[1])|fv(t[2])
 assert t[0]=='Q';return fv(t[2])-{ts[t[1]][1]}
root=C['templates'][-1];goal=import_(C,root['output']);premise,out=im(goal);ec,funf=both(premise)
assert ec==All(6,Not(App(17,6,6)))and funf==Fun(23,17,19)
d27,ex28=both(ex(out,27));assert d27==Dold(27);body=ex(ex28,28);oldbody,fg=both(body);funh,graph=both(fg);assert funh==Fun(27,17,21)and graph==Compose(25,23,27)
d28,rest=both(oldbody);well,rest=both(rest);pp,rest=both(rest);uu,rest=both(rest);cl,rest=both(rest);empty,na=both(rest)
assert d28==Dold(28)and well==Well(27,28)
for key,val in [('P_row3',pp),('U_row3',uu),('Class_row3',cl),('EmptyClass_row3',empty),('NoApp_empty3',na)]:assert val==import_(C,C['definitions'][key])
assert na==All(6,All(7,Not(App(27,6,7))))
assert fv(goal)=={1,17,19,21,23,25}and fv(premise)=={1,17,19,23}
# Same actual witness source and the two paid maps, including their exact bodies.
sourcecalls=[r for r in root['proof']if r['rule']=='CALL'and r['args'][0]=='c1Coordinates_emptySupportedPUEmptyClassExistsFixed'];assert len(sourcecalls)==1 and sourcecalls[0]['args'][1:]==[[],[]]
byname={s['name']:s for s in C['templates']};sourceout=import_(C,byname[sourcecalls[0]['args'][0]]['output']);assert sourceout==ExD(27,Ex(28,oldbody))
mapname='c1Coordinates_conditionalExistentialMapWithVacuity';maps=[r for r in root['proof']if r['rule']=='CALL'and r['args'][0]==mapname];assert len(maps)==2
seen={C['terms'][r['args'][1][0]][1]:tuple(import_(C,a)for a in r['args'][1][1:])for r in maps}
assert seen=={28:(premise,oldbody,body),27:(premise,And(d27,Ex(28,oldbody)),And(d27,Ex(28,body)))}
# Recover literal canonical C1 scope, with no assumption that it equals the old definitions.
j=import_(X,X['roots']['X0Composition_X17']);assert X['roots']['X0Composition_X17']==9457;scope={}
for name,z,isclass in [('Y',19,True),('Z',21,True),('f',23,False),('g',25,False)]:
 for v in(z,z+1):d,j=ad(j,v);scope[name+'D'+str(v)]=d
 for key in(['Well','P','U','Class']if isclass else['Well','P','U']):v,j=im(j);scope[name+key]=v
funpair,cgoal=im(j);cff,cfgg=both(funpair);cd27,cex28=both(ex(cgoal,27));cd28,rest=both(ex(cex28,28));cw,rest=both(rest);cp,rest=both(rest);cu,rest=both(rest);cf,cc=both(rest)
actual_ids={'fun_f':8258,'fun_g':8317,'output':9426,'D27':589,'D28':594,'Well':2210,'P':7079,'U':9325,'Fun':9385,'Compose':9402}
for a,key in[(cff,'fun_f'),(cfgg,'fun_g'),(cgoal,'output'),(cd27,'D27'),(cd28,'D28'),(cw,'Well'),(cp,'P'),(cu,'U'),(cf,'Fun'),(cc,'Compose')]:assert a==import_(X,actual_ids[key])
# Independent hygienic Compose definition at actual depth10, probe4096.
def hd(x,depth):q=19+depth;return Q(q,I(R(1,q),R(x,q)))
def ha(depth,fn):v=19+depth;return Q(v,I(hd(v,depth+1),fn(v,depth+1)))
def he(depth,fn):v=19+depth;return Ex(v,And(hd(v,depth+1),fn(v,depth+1)))
def hs(x,s,depth):return ha(depth,lambda k,d:Iff(R(s,k),Nb(k,x,4096)))
def hb(x,y,s,depth):return ha(depth,lambda k,d:Iff(R(s,k),Or(Nb(k,x,4096),Nb(k,y,4096))))
def hp(x,y,p,depth):return he(depth,lambda s,d:he(d,lambda t,dd:And(hs(x,s,dd),And(hb(x,y,t,dd),hb(s,t,p,dd)))))
def happ(row,x,y,depth):return he(depth,lambda p,d:And(R(row,p),hp(x,y,p,d)))
ccompose=ha(10,lambda x,d:ha(d,lambda z,dd:Iff(happ(27,x,z,dd),he(dd,lambda y,ddd:And(happ(23,x,y,ddd),happ(25,y,z,ddd))))))
assert cc==ccompose
# Independently load the exact narrow numeric R00 alias reader and replay every new row.
rp=pins['reader'][0];rb=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 rb.append(st)
env={'__file__':str(rp)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay_alias'];done,sizes,depths,counts=replay(C);assert len(done)==144
assert root['parameters']==root['guards']==[]and len(root['disequalities'])==247
assert all(C['terms'][a][0]==C['terms'][b][0]=='NUM'and C['terms'][a][1]!=C['terms'][b][1]for a,b in root['disequalities'])
# Mutations exercise native checks independently of exact transformed-row comparison.
negative=[]
for mode in('root_HYP','self_MP','bad_GEN','wrong_head_argument','bad_alias','stale_CALL','missing_CALL_metadata','wrong_final_formula','missing_guard_first','missing_guard_middle','missing_guard_last','witness_map27_to28'):
 assert time.monotonic()-start<25;bad=copy.deepcopy(C);sc=bad['templates'][-1];idx={tuple(z):i for i,z in enumerate(bad['terms'])}
 if mode=='root_HYP':sc['proof'][0]['rule']='HYP'
 elif mode=='self_MP':
  j,r=next((j,r)for j,r in enumerate(sc['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='bad_GEN':next(r for r in sc['proof']if r['rule']=='GEN')['args'][0]=idx['NUM',20]
 elif mode=='wrong_head_argument':next(r for s in bad['templates'][95:]for r in s['proof']if r['rule']=='H5')['args'].reverse()
 elif mode=='bad_alias':next(r for s in bad['templates'][95:]for r in s['proof']if r['rule']=='CODE_ALIAS_R00')['formula']=idx['NUM',0]
 elif mode=='stale_CALL':next(r for r in sc['proof']if r['rule']=='CALL'and r['args'][0].startswith('c1Coordinates_'))['args'][0]='emptySupportedPUEmptyClassExistsFixed'
 elif mode=='missing_CALL_metadata':next(r for r in sc['proof']if r['rule']=='CALL')['args'].pop()
 elif mode=='wrong_final_formula':sc['output']=C['definitions']['Composition_row_body']
 elif mode.startswith('missing_guard'):
  i={'missing_guard_first':0,'missing_guard_middle':123,'missing_guard_last':246}[mode];del sc['disequalities'][i]
 else:
  next(r for r in sc['proof']if r['rule']=='CALL'and r['args'][0]==mapname and bad['terms'][r['args'][1][0]]==['NUM',27])['args'][1][0]=idx['NUM',28]
 try:replay(bad)
 except(AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(('accepted mutation',mode))
assert time.monotonic()-start<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C1_WHOLE_WITNESS_NATIVE_PASS','pins':{k:h for k,(p,h)in pins.items()},'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'templates':len(done),'literal_parent_templates':95,'rebuilt_templates':49,'rebuilt_rows':rowcount,'root_rows':len(root['proof']),'root_guards':247,'primitive_rule_counts':dict(counts),'source_C1_root':9457,'canonical_C1_fields':actual_ids,'old_endpoint_free':sorted(fv(goal)),'old_premise_free':sorted(fv(premise)),'same_source_witness_calls':1,'existential_map_binders':sorted(seen),'source_shadowing_preserved':True,'exact_hygienic_compose_reconstructed':True,'negative_controls':negative,'seconds':time.monotonic()-start,'scope':'Exact old-definition EmptyClass17 AND inputFun23_X17_Y19 implies same row27/support28 typed U composition witness. Canonical premise/P/U/Fun/Compose conversion and full C1/X0 remain open. Native finite certificate with exact R00 alias, not a Lean/MM0 kernel proof.'}
with(H/'actual-c1-whole-witness-independent-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
