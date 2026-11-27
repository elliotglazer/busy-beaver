from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization')
H=ROOT/'lanes/equality-seed/full-q-n-calculus';S=ROOT/'lanes/k-schema/viable-alternative';QDIR=ROOT/'lanes/q-machine/viable-alternative';start=time.monotonic()
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';OP='39b2264ae1ec5c42bb94046fc34131b0e13379e047595ed27c57508259271ebd';WP='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'
spec={
'outer':(H/'native-c1-gamma8-outer-member-certificate.json','16c032a2b5fe38d1d627caa39dbeb861602fed982d94374b3422837931d65745'),
'app':(S/'native-c1-gamma2-app-certificate.json','a110cd1b355b244b546782b538c73897b923fa9c81852de72cb57d49fcb25268'),
'diag':(H/'native-c1-gamma8-inner-diagonal-app-certificate.json','e1f12eb53f2954c349e0509e9cb15b4b8893da079588313fc493f68eb10aa4ac'),
'edge':(H/'native-c1-gamma8-inner-edge-app-certificate.json','a384039de0a066d9981f1751dcff7271bb22bd62c66a1fb9362d7e39f26b8d7e'),
'well_param':(S/'native-c1-gamma0-well_param-certificate.json','6e1a5605040f8910ceea26a2006cfd43ce51a28f0423f50dbd2d8fabccff2eff'),
'well_B':(S/'native-c1-gamma2-well_param-certificate.json','5eaadfc9353c025cc7c557a46f2da6c9dbd754f2a4d324f3a6a008d6e19f6215'),
'well_output':(S/'native-c1-gamma2-well_output-certificate.json','3c32b29cd589f8e6063d5f6adf090b004bd45e517279db2e645ec9859aada9a6'),
'domains':(QDIR/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
'ops':(H/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
cs={a:load(*v) for a,v in spec.items()};src=load(S/'x0-full-definition-block-v1.json',XP);aligned=load(S/'native-c1-whole-p-both-outer-certificate.json',OP)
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
D=cs['outer']['definitions'];old=ci(cs['outer'],D['OriginalOldGamma8']);middle=ci(cs['outer'],D['OuterMemberAlignedOldGamma8']);target=ci(src,6881)
assert old==ci(aligned,9047) and target==ci(cs['outer'],D['ActualGamma8'])
F=t('NUM',1)
def both(a):
 z=local[a];assert z[0]=='I' and z[2]==F;z=local[z[1]];assert z[0]=='I';a,z=z[1],local[z[2]];assert z[0]=='I' and z[2]==F;return a,z[1]
def clauses(a):
 r=[]
 for _ in range(10):b,a=both(a);r.append(b)
 return r+[a]
assert clauses(ci(aligned,9149))[8]==old and clauses(ci(src,7073))[8]==target
leaves={}
def register(a,n,args=()):
 f=native(a,n,list(args));z=local[f];assert z[0]=='I';leaves[(z[1],z[2])]=(a,n,list(args));return z[1:]
pw=register('well_param','c1Gamma0CanonicalWell31_32ToOld');ow=register('well_output','c1Gamma2OldWell35_36ToCanonical')
assert pw==[ci(cs['outer'],D['ActualWellA']),ci(cs['outer'],D['AlignedWellA'])]
assert ow==[ci(cs['outer'],D['AlignedWellOutput']),ci(cs['outer'],D['ActualWellOutput'])]
pb=register('well_B','c1Gamma2CanonicalWell33_34ToOld');assert pb==[ci(cs['outer'],D['ActualWellB']),ci(cs['outer'],D['AlignedWellB'])]
app_calls=[]
for row,key in ((29,'AppSource'),(35,'AppOutput')):
 args=[t('NUM',row)];f=register('app','c1Gamma2AppRowToCanonical',args);r=register('app','c1Gamma2CanonicalAppToRow',args)
 assert f==[ci(cs['outer'],D['Aligned'+key]),ci(cs['outer'],D['Actual'+key])] and r==f[::-1]
 app_calls.append({'row':row,'key':key,'old':f[0],'actual':f[1]})
for alias,row,key,fn,rn in [('diag',31,'AppParameterA','c1Gamma8InnerDiagonalAppRowToCanonical','c1Gamma8CanonicalInnerDiagonalAppToRow'),('edge',33,'AppParameterB','c1Gamma8InnerEdgeAppRowToCanonical','c1Gamma8CanonicalInnerEdgeAppToRow')]:
 args=[t('NUM',row)];f=register(alias,fn,args);r=register(alias,rn,args)
 assert f==[ci(cs['outer'],D['Aligned'+key]),ci(cs['outer'],D['Actual'+key])] and r==f[::-1]
 app_calls.append({'parent':alias,'row':row,'key':key,'old':f[0],'actual':f[1]})
nbf=register('ops','neighborhoodProbe100To4096',[t('NUM',37),t('NUM',38)])
nbr=register('ops','neighborhoodProbe4096To100',[t('NUM',37),t('NUM',38)])
assert nbf==[ci(cs['outer'],D['AlignedNb']),ci(cs['outer'],D['ActualNb'])] and nbr==nbf[::-1]
for row in range(31,40):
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
p=call('outer','c1Gamma8OldToOuterMemberAligned');assert rows[p]['formula']==t('I',old,middle)
q=prove(middle,target);last=comp(p,q);output=t('I',old,target);assert rows[last]['formula']==output
for v in (29,35):
 args=(t('NUM',v),)
 assert ('app','c1Gamma2AppRowToCanonical',args) in used and ('app','c1Gamma2CanonicalAppToRow',args) in used
for alias,v,fn,rn in [('diag',31,'c1Gamma8InnerDiagonalAppRowToCanonical','c1Gamma8CanonicalInnerDiagonalAppToRow'),('edge',33,'c1Gamma8InnerEdgeAppRowToCanonical','c1Gamma8CanonicalInnerEdgeAppToRow')]:
 for name in (fn,rn):assert (alias,name,(t('NUM',v),)) in used
for name in ('neighborhoodProbe100To4096','neighborhoodProbe4096To100'):assert ('ops',name,(t('NUM',37),t('NUM',38))) in used
pins={a:p for a,(_,p) in spec.items()}
link={'format':'concrete-c1-gamma8-linked-native-v1','parent_pins':pins,'terms':local,'proof':rows,'endpoint':last,'output':output,'definitions':{'OriginalOldGamma8':old,'OuterMemberAlignedOldGamma8':middle,'ActualGamma8':target},'source_P0_Gamma8':[9149,9047,7073,6881],'aligned_c1_p_sha256':OP,'full_x0_sha256':XP,'whole_witness_sha256':WP,'app_instances':app_calls,'meaning':'Exact C1 Gamma8 old9047 to canonical6881 by paid native alpha and checked CALL/MP/closed GEN of every finite parent. Matrix is App(source,x,y) AND (Nb(x,y) AND ExD z (App(A,z,z) AND App(B,z,y))); the edge order is z,y. All parameter/support/filter/member/inner binders and probe changes are paid. No C2 label-map inference, other clause, P0/P/U/X0 or kernel claim.'}
def check(c):
 assert c['parent_pins']==pins and c['terms']==local and c['definitions']==link['definitions'] and c['app_instances']==app_calls
 assert c['source_P0_Gamma8']==[9149,9047,7073,6881] and c['full_x0_sha256']==XP and c['aligned_c1_p_sha256']==OP and c['whole_witness_sha256']==WP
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
bad('wrong P0 clause',lambda c:c['source_P0_Gamma8'].__setitem__(1,8764))
bad('wrong actual target',lambda c:c['source_P0_Gamma8'].__setitem__(3,6141))
bad('unverified parent',lambda c:c['parent_pins'].__setitem__('app','0'*64))
bad('unproved substitution rule',lambda c:c['proof'][0].__setitem__('rule','SUBST'))
bad('unpaid outer alpha',lambda c:c['proof'][0].__setitem__('export','gamma0Identity'))
mi=next(i for i,r in enumerate(rows) if r['rule']=='MP');gi=next(i for i,r in enumerate(rows) if r['rule']=='GEN')
bad('MP future',lambda c:c['proof'][mi]['args'].__setitem__(0,len(rows)))
bad('GEN future',lambda c:c['proof'][gi]['args'].__setitem__(1,len(rows)))
bad('wrong GEN binder',lambda c:c['proof'][gi]['args'].__setitem__(0,t('NUM',1)))
for alias,v,fn,rn in [('app',29,'c1Gamma2AppRowToCanonical','c1Gamma2CanonicalAppToRow'),('diag',31,'c1Gamma8InnerDiagonalAppRowToCanonical','c1Gamma8CanonicalInnerDiagonalAppToRow'),('edge',33,'c1Gamma8InnerEdgeAppRowToCanonical','c1Gamma8CanonicalInnerEdgeAppToRow')]:
 for name,other in ((fn,rn),(rn,fn)):
  j=next(i for i,r in enumerate(rows) if r.get('parent')==alias and r.get('export')==name and r['args']==[t('NUM',v)])
  bad('wrong variance '+name,lambda c,j=j,other=other:c['proof'][j].__setitem__('export',other))
  bad('wrong relation '+name,lambda c,j=j:c['proof'][j]['args'].__setitem__(0,t('NUM',35)))
j=next(i for i,r in enumerate(rows) if r.get('parent')=='edge')
bad('edge falsely cast as diagonal',lambda c:(c['proof'][j].__setitem__('parent','diag'),c['proof'][j].__setitem__('export','c1Gamma8InnerDiagonalAppRowToCanonical')))
j=next(i for i,r in enumerate(rows) if r.get('export')=='neighborhoodProbe100To4096')
bad('Nb probe direction swapped',lambda c:c['proof'][j].__setitem__('export','neighborhoodProbe4096To100'))
bad('Nb coordinate order swapped',lambda c:c['proof'][j]['args'].reverse())
bad('wrong diagonal parameter field',lambda c:c['app_instances'][2].__setitem__('row',33))
bad('wrong final conclusion',lambda c:c.__setitem__('output',target))
for alias,fn,forbidden in [('app','c1Gamma2AppRowToCanonical',(5,39)),('diag','c1Gamma8InnerDiagonalAppRowToCanonical',(5,40)),('edge','c1Gamma8InnerEdgeAppRowToCanonical',(5,40))]:
 for row in forbidden:
  try:native(alias,fn,[t('NUM',row)])
  except AssertionError:negative.append('forbidden '+alias+' row '+str(row))
  else:raise AssertionError('forbidden row accepted')
raw=(json.dumps(link,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20 and time.monotonic()-start<25
out=H/'native-c1-gamma8-linked-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'status':'COMPLETE_C1_GAMMA8_NATIVE_LINK_PASS_PENDING_INDEPENDENT_REVIEW','utc':datetime.now(timezone.utc).isoformat(),'certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'linked_rows':len(rows),'local_terms':len(local),'parents':pins,'native_templates_replayed':{a:len(c['templates']) for a,c in cs.items()},'new_outer_member_parent':pins['outer'],'all_eight_App_directions_used':True,'negative_controls':negative,'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':link['meaning']}
out=H/'native-c1-gamma8-linked-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
