from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization')
H=ROOT/'lanes/equality-seed/full-q-n-calculus';S=ROOT/'lanes/k-schema/viable-alternative';QDIR=ROOT/'lanes/q-machine/viable-alternative';start=time.monotonic()
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';OP='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535';WP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'
spec={
'outer':(H/'native-u-output-pt-gamma6-outer-member-certificate.json','0e57dc557b284e0beea3b1e08e14d348125e9b63a2e0f0d18e1306a49564a049'),
'app':(ROOT/'lanes/logical-basis/bb195-metatheory/native-u-ps-gamma8-app-certificate.json','bc99caf62ab30c9f0c0f45ed7eed14cc7600c3c1019342adf88f3d261cc7cb6d'),
'diag':(H/'native-u-output-pt-gamma6-diagonal-app-certificate.json','b8dc979b40c3b6cf083ed2c682431db77f74402ba55a04c5fb722424c47c7796'),
'well_param':(ROOT/'lanes/logical-basis/bb195-metatheory/native-u-ps-gamma6-well-certificate.json','5c4bbd2a8e7c55b26c1b4c21d6785bb4198c18f90d98c1014395bc94e76e586b'),
'well_output':(QDIR/'native-u-output-pt-gamma0-well-certificate.json','bf918273fd4d117c013efc1febcbe45afb4e4e30b6dfcdf2422bc48e1000ab1f'),
'domains':(QDIR/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
'ops':(H/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
cs={a:load(*v) for a,v in spec.items()};src=load(S/'x0-full-definition-block-v1.json',XP);aligned=load(S/'native-c2-whole-witness-coordinate-certificate.json',WP);paid=load(QDIR/'native-old-u-four-outer-linked-certificate.json',OP)
reader=H/'review_native_r00_erasure.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='92919e8e1571540dcc260f45f77c9b74a5223fd472f72a2ea059bcb53d4b7b35';part=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 part.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=part,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay']
for a,c in cs.items():
 assert not any(r['rule']=='CODE_ALIAS_R00' for s in c['templates'] for r in s['proof']);replay(c)
schemas={a:{s['name']:s for s in c['templates']} for a,c in cs.items()}
local=[];ix={}
def t(k,*args):
 key=(k,*args)
 if key not in ix:assert len(local)<12000;ix[key]=len(local);local.append(list(key))
 return ix[key]
def ci(c,j,bd=None):
 bd=bd or {};memo={}
 def go(i):
  if i in bd:return bd[i]
  if i in memo:return memo[i]
  z=c['terms'][i]
  if z[0]=='NUM':r=t(*z)
  else:assert z[0] in ('I','R','Q','E');r=t(z[0],go(z[1]),go(z[2]))
  memo[i]=r;return r
 return go(j)
def native(alias,name,args):
 sc=schemas[alias][name];assert len(args)==len(sc['parameters']) and not sc['guards'];bd=dict(zip(sc['parameters'],args))
 for x,y in sc['disequalities']:
  a,b=local[ci(cs[alias],x,bd)],local[ci(cs[alias],y,bd)];assert a[0]==b[0]=='NUM' and a[1]!=b[1]
 return ci(cs[alias],sc['output'],bd)
rows=[]
def call(a,n,args=()):
 f=native(a,n,list(args));rows.append({'rule':'CALL','parent':a,'export':n,'args':list(args),'formula':f});return len(rows)-1
def mp(p,q):
 a=local[rows[p]['formula']];assert a[0]=='I' and a[1]==rows[q]['formula'];rows.append({'rule':'MP','args':[p,q],'formula':a[2]});return len(rows)-1
def gen(x,p):
 assert local[x][0]=='NUM';rows.append({'rule':'GEN','args':[x,p],'formula':t('Q',x,rows[p]['formula'])});return len(rows)-1
def comp(p,q):
 a=local[rows[p]['formula']];b=local[rows[q]['formula']];assert a[0]==b[0]=='I' and a[2]==b[1];h=call('ops','composition',(a[1],a[2],b[2]));return mp(mp(h,p),q)
D=cs['outer']['definitions'];old=ci(cs['outer'],D['OriginalOldGamma6']);middle=ci(cs['outer'],D['OuterMemberAlignedOldGamma6']);target=ci(src,12822)
assert target==ci(cs['outer'],D['ActualGamma6'])
F=t('NUM',1)
def both(a):
 z=local[a];assert z[0]=='I' and z[2]==F;z=local[z[1]];assert z[0]=='I';a,z=z[1],local[z[2]];assert z[0]=='I' and z[2]==F;return a,z[1]
def clauses(a):
 r=[]
 for _ in range(10):b,a=both(a);r.append(b)
 return r+[a]
@lru_cache(None)
def fv(a):
 z=local[a]
 if z[0]=='NUM':assert z[1]==1;return frozenset()
 if z[0]=='R':return frozenset(local[v][1] for v in z[1:])
 if z[0]=='I':return fv(z[1])|fv(z[2])
 assert z[0]=='Q';return fv(z[2])-{local[z[1]][1]}
@lru_cache(None)
def labs(a):
 z=local[a]
 if z[0]=='NUM':assert z[1]==1;return frozenset()
 if z[0]=='R':return frozenset(local[v][1] for v in z[1:])
 if z[0]=='I':return labs(z[1])|labs(z[2])
 return labs(z[2])|{local[z[1]][1]}
@lru_cache(None)
def subst(a,x,y):
 z=local[a]
 if z[0]=='NUM':return a
 if z[0]=='R':return t('R',*(t('NUM',y if local[v][1]==x else local[v][1]) for v in z[1:]))
 if z[0]=='I':return t('I',subst(z[1],x,y),subst(z[2],x,y))
 n,b=local[z[1]][1],z[2]
 if n==x or x not in fv(b):return a
 if n==y:
  fresh=1+max(labs(b)|{x,y});b=subst(b,n,fresh);n=fresh
 return t('Q',t('NUM',n),subst(b,x,y))
common=subst(ci(aligned,7385),17,28)
assert clauses(common)[6]==old==subst(ci(aligned,6941),17,28) and clauses(ci(src,13158))[6]==target
assert fv(old)==fv(target)=={1,28}
assert ci(paid,1214)==ci(paid,paid['definitions']['AlignedOldPT'])==subst(ci(aligned,7457),42,26)
up=local[ci(paid,1214)];assert up[0]=='Q' and local[up[1]]==['NUM',17]
up=local[local[up[2]][2]];assert up[0]=='Q' and local[up[1]]==['NUM',20]
assert local[local[local[up[2]][2]][2]][2]==ci(aligned,7385)
leaves={}
def register(a,n,args=()):
 f=native(a,n,list(args));z=local[f];assert z[0]=='I';leaves[(z[1],z[2])]=(a,n,list(args));return z[1:]
pw=register('well_param','actual10861ToOldWell30Support31');ow=register('well_output','oldWell32Support33ToActual11618')
assert pw==[ci(cs['outer'],D['ActualWellParam']),ci(cs['outer'],D['AlignedWellParam'])]
assert ow==[ci(cs['outer'],D['AlignedWellOutput']),ci(cs['outer'],D['ActualWellOutput'])]
app_calls=[]
for row,key in ((28,'AppSource'),(32,'AppOutput')):
 args=[t('NUM',row)];f=register('app','uPSGamma8AppOldToActual',args);r=register('app','uPSGamma8AppActualToOld',args)
 assert f==[ci(cs['outer'],D['Aligned'+key]),ci(cs['outer'],D['Actual'+key])] and r==f[::-1]
 app_calls.append({'row':row,'key':key,'old':f[0],'actual':f[1]})
args=[t('NUM',30)];df=register('diag','outputPTGamma6DiagonalAppRowToCanonical',args);dr=register('diag','outputPTGamma6CanonicalDiagonalAppToRow',args)
assert df==[ci(cs['outer'],D['AlignedAppParameter']),ci(cs['outer'],D['ActualAppParameter'])] and dr==df[::-1]
app_calls.append({'row':30,'key':'DiagonalAppParameter','old':df[0],'actual':df[1]})
for row in range(30,36):
 for name in ('domainProbe2ToFresh','domainFreshToProbe2'):register('domains',name,[t('NUM',row),t('NUM',row+1)])
used={}
@lru_cache(None)
def prove(a,b):
 assert time.monotonic()-start<25
 if a==b:return call('ops','gamma0Identity',(a,))
 if (a,b) in leaves:
  al,n,args=leaves[a,b];used[(al,n,tuple(args))]=used.get((al,n,tuple(args)),0)+1;return call(al,n,args)
 s,u=local[a],local[b];assert s[0]==u[0],('missing conversion',a,b,s[:2],u[:2])
 if s[0]=='I':
  p=prove(u[1],s[1]);q=prove(s[2],u[2]);h=call('ops','gamma0ImplicationCongruence',(s[1],u[1],s[2],u[2]));return mp(mp(h,p),q)
 assert s[0]=='Q' and s[1]==u[1],('missing binder conversion',a,b,s[:2],u[:2])
 p=prove(s[2],u[2]);g=gen(s[1],p);h=call('ops','distribution',(s[2],u[2],s[1]));return mp(h,g)
p=call('outer','outputPTGamma6OldToOuterMemberAligned');assert rows[p]['formula']==t('I',old,middle)
q=prove(middle,target);last=comp(p,q);output=t('I',old,target);assert rows[last]['formula']==output
for v in (28,32):
 args=(t('NUM',v),)
 assert ('app','uPSGamma8AppOldToActual',args) in used and ('app','uPSGamma8AppActualToOld',args) in used
assert ('diag','outputPTGamma6DiagonalAppRowToCanonical',(t('NUM',30),)) in used and ('diag','outputPTGamma6CanonicalDiagonalAppToRow',(t('NUM',30),)) in used
pins={a:p for a,(_,p) in spec.items()}
link={'format':'concrete-u-output-pt-gamma6-linked-native-v1','parent_pins':pins,'terms':local,'proof':rows,'endpoint':last,'output':output,'definitions':{'OriginalOldGamma6':old,'OuterMemberAlignedOldGamma6':middle,'ActualGamma6':target},'source_P0_Gamma6':[7385,6941,13158,12822],'paid_outer_u_sha256':OP,'full_x0_sha256':XP,'whole_witness_sha256':WP,'app_instances':app_calls,'whole_substitution':[17,28],'paid_old_PT':1214,'meaning':'Exact forward output PT Gamma6 common whole S(oldP0_7385,17,28) clause6941 to actual12822 by paid native alpha and checked CALL/MP/closed GEN of every finite parent. The matrix is App(source,x,y) AND App(parameter,x,x); both ordinary and diagonal App proofs are consumed. No label-map inference, other clause, P0/P/U/X0 or kernel claim.'}
def check(c):
 assert c['parent_pins']==pins and c['terms']==local and c['definitions']==link['definitions'] and c['app_instances']==app_calls
 assert c['source_P0_Gamma6']==[7385,6941,13158,12822] and c['full_x0_sha256']==XP and c['paid_outer_u_sha256']==OP and c['whole_witness_sha256']==WP and c['whole_substitution']==[17,28] and c['paid_old_PT']==1214
 done=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':f=native(r['parent'],r['export'],r['args'])
  elif r['rule']=='MP':
   p,q=r['args'];assert 0<=p<j and 0<=q<j;z=local[done[p]];assert z[0]=='I' and z[1]==done[q];f=z[2]
  else:
   assert r['rule']=='GEN';x,p=r['args'];assert 0<=p<j and local[x][0]=='NUM';f=t('Q',x,done[p])
  assert f==r['formula'];done.append(f)
 assert c['endpoint']==len(done)-1 and done[-1]==c['output']==output
check(link);negative=[]
def bad(name,edit):
 c=copy.deepcopy(link);edit(c)
 try:check(c)
 except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError('accepted '+name)
bad('wrong P0 clause',lambda c:c['source_P0_Gamma6'].__setitem__(1,8764))
bad('wrong actual target',lambda c:c['source_P0_Gamma6'].__setitem__(3,6141))
bad('unverified parent',lambda c:c['parent_pins'].__setitem__('app','0'*64))
bad('unproved substitution rule',lambda c:c['proof'][0].__setitem__('rule','SUBST'))
bad('unpaid outer alpha',lambda c:c['proof'][0].__setitem__('export','gamma0Identity'))
mi=next(i for i,r in enumerate(rows) if r['rule']=='MP');gi=next(i for i,r in enumerate(rows) if r['rule']=='GEN')
bad('MP future',lambda c:c['proof'][mi]['args'].__setitem__(0,len(rows)))
bad('GEN future',lambda c:c['proof'][gi]['args'].__setitem__(1,len(rows)))
bad('wrong GEN binder',lambda c:c['proof'][gi]['args'].__setitem__(0,t('NUM',1)))
for name in ('outputPTGamma6DiagonalAppRowToCanonical','outputPTGamma6CanonicalDiagonalAppToRow'):
 j=next(i for i,r in enumerate(rows) if r.get('parent')=='diag' and r.get('export')==name)
 other='outputPTGamma6CanonicalDiagonalAppToRow' if name=='outputPTGamma6DiagonalAppRowToCanonical' else 'outputPTGamma6DiagonalAppRowToCanonical'
 bad('wrong diagonal implication direction '+name,lambda c,j=j,other=other:c['proof'][j].__setitem__('export',other))
 bad('wrong diagonal parameter '+name,lambda c,j=j:c['proof'][j]['args'].__setitem__(0,t('NUM',28)))
 def ordinary(c,j=j):
  c['proof'][j]['parent']='app';c['proof'][j]['export']='uPSGamma8AppOldToActual'
 bad('unproved ordinary-to-diagonal cast '+name,ordinary)
bad('wrong common substitution',lambda c:c['whole_substitution'].__setitem__(1,26))
bad('wrong U occurrence',lambda c:c.__setitem__('paid_old_PT',1163))
bad('wrong final conclusion',lambda c:c.__setitem__('output',target))
for row in (5,36):
 try:native('diag','outputPTGamma6DiagonalAppRowToCanonical',[t('NUM',row)])
 except AssertionError:negative.append('forbidden diagonal App row '+str(row))
 else:raise AssertionError('forbidden row accepted')
raw=(json.dumps(link,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20 and time.monotonic()-start<25
out=H/'native-u-output-pt-gamma6-linked-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'status':'COMPLETE_OUTPUT_PT_GAMMA6_NATIVE_LINK_PASS_PENDING_INDEPENDENT_REVIEW','utc':datetime.now(timezone.utc).isoformat(),'certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'linked_rows':len(rows),'local_terms':len(local),'parents':pins,'native_templates_replayed':{a:len(c['templates']) for a,c in cs.items()},'new_outer_member_parent':pins['outer'],'all_six_App_directions_used':True,'negative_controls':negative,'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':link['meaning']}
out=H/'native-u-output-pt-gamma6-linked-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
