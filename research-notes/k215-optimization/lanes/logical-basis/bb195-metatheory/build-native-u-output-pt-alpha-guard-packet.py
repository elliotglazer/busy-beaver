from pathlib import Path
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent;ROOT=H.parents[2];Q=ROOT/'lanes/q-machine/viable-alternative';S=ROOT/'lanes/k-schema/viable-alternative';start=time.monotonic()
def load(p,h):
 raw=p.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==h
 return json.loads(raw)
spec={
'outer':(H/'native-u-output-pt-outer-supplier-certificate.json','0da303a9933526844833394b19cc7d927b6d8f488cfb1b7cb0272a143c6c3437'),
'subset':(H/'native-u-output-pt-subset-supplier-certificate.json','44f760859f0c894c5ea0b0e68a16a883b2e9953bfe2eba894d75b6b892cdba30'),
'well':(H/'native-u-output-pt-well-supplier-certificate.json','f37aa694ff784cbae4f4fc118449f7c4b98da8e9f2d873d5e7dc82d9d9399b61'),
'domains':(Q/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089')}
cs={k:load(*v)for k,v in spec.items()}
UP='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';IP='0a11951069c2408f37152265e335a2f85fd4272d8bb928bac1f4943c5f1436af'
u=load(Q/'native-old-u-four-outer-linked-certificate.json',UP);xc=load(S/'x0-full-definition-block-v1.json',XP);intake=load(H/'forward-output-pt-exact-intake.json',IP)
reader=H/'check-native-library-q218.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
prefix=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 prefix.append(st)
e={'__file__':str(reader)};exec(compile(ast.Module(body=prefix,type_ignores=[]),str(reader),'exec'),e);replay=e['ns']['replay']
for c in cs.values():
 assert not any(r['rule']=='CODE_ALIAS_R00'for s in c['templates']for r in s['proof']);replay(c)
local=[];ix={}
def t(k,*a):
 z=(k,*a)
 if z not in ix:assert len(local)<15000;ix[z]=len(local);local.append(list(z))
 return ix[z]
def ci(c,j,bd=None):
 bd=bd or {};memo={}
 def go(i):
  if i in bd:return bd[i]
  if i in memo:return memo[i]
  a=c['terms'][i]
  if a[0]=='NUM':z=t(*a)
  else:assert a[0]in('R','E','I','Q');z=t(a[0],go(a[1]),go(a[2]))
  memo[i]=z;return z
 return go(j)
schemas={k:{s['name']:s for s in c['templates']}for k,c in cs.items()}
def native(k,name,args=()):
 s=schemas[k][name];assert len(s['parameters'])==len(args)and not s['guards'];bd=dict(zip(s['parameters'],args))
 for a,b in s['disequalities']:
  x,y=local[ci(cs[k],a,bd)],local[ci(cs[k],b,bd)];assert x[0]==y[0]=='NUM'and x[1]!=y[1]
 return ci(cs[k],s['output'],bd)
old=ci(u,u['definitions']['AlignedOldPT']);assert old==ci(u,1214)==ci(cs['outer'],cs['outer']['definitions']['ExactUAlignedOldPT1214'])
aligned=ci(cs['outer'],cs['outer']['definitions']['MatrixAlignedOldPT28_29']);actual=ci(xc,13164)
assert aligned==ci(intake,intake['roots']['proposed_outer_aligned_old_PT_UNPROVED'])
def pparts(j,labels):
 ds=[]
 for v in labels:
  q=local[j];assert q[0]=='Q'and local[q[1]]==['NUM',v];a=local[q[2]];assert a[0]=='I';ds.append(a[1]);j=a[2]
 a=local[j];assert a[0]=='I';well,j=a[1:];a=local[j];assert a[0]=='I';sub,p0=a[1:]
 return ds+[well,sub,p0]
op=pparts(aligned,(28,29));np=pparts(actual,(28,29));assert pparts(old,(17,20))[-1]!=op[-1]
assert op[-1]==ci(cs['outer'],cs['outer']['definitions']['CommonCaptureSafeP0'])==ci(intake,intake['roots']['old_common_P0'])
assert np[-1]==ci(xc,13158)and np[2]==ci(xc,10037)and np[3]==ci(xc,12423)
assert [ci(cs['well'],cs['well']['definitions'][k])for k in('ActualWell10037','OldWell28Support29')]==[np[2],op[2]]
assert [ci(cs['subset'],cs['subset']['definitions'][k])for k in('ActualOutputPTSubset12423','OldAlignedOutputPTSubset')]==[np[3],op[3]]
rows=[];exports={}
def call(k,name,label,expected):
 f=native(k,name);assert f==expected,(name,f,expected);exports[label]=len(rows);rows.append({'rule':'CALL','parent':k,'export':name,'args':[],'formula':f})
call('outer','oldOutputPT17_20ToAligned28_29','paid_outer_forward',t('I',old,aligned))
call('domains','domain28_toFixed','domain28_reverse',t('I',np[0],op[0]))
call('domains','domain29_toFixed','domain29_reverse',t('I',np[1],op[1]))
call('well','actualWell10037ToOldWell28Support29','well_reverse',t('I',np[2],op[2]))
call('subset','actualOutputPTSubset12423ToOldAligned','subset_reverse',t('I',np[3],op[3]))
pins={a:v[1]for a,v in spec.items()};F=t('NUM',1)
packet={'format':'output-pt-closed-alpha-guard-leaves-v1','parent_pins':pins,'source_pins':{'paid_outer_U':UP,'full_X0':XP,'intake':IP},'terms':local,'proof':rows,'exports':exports,'definitions':{'ExactUAlignedOldPT1214':old,'MatrixAlignedOldPT28_29':aligned,'ActualPT13164':actual,'old_guard_fields':op,'actual_guard_fields':np},'pending_P0_interface':{'actual_source_term':13158,'old_common_formula':op[-1],'direction':'old_to_actual','proof_export':None},'meaning':'Five actual closed native leaves: old-to-aligned output-PT alpha and four actual-to-old guards. No P0 assumption or implication, whole-PT implication, or U theorem is exported.'}
def check(c):
 assert c['parent_pins']==pins and c['source_pins']==packet['source_pins']and c['terms']==local and c['definitions']==packet['definitions'];assert c['pending_P0_interface']==packet['pending_P0_interface']and c['exports']==exports;assert len(c['proof'])==5
 for j,r in enumerate(c['proof']):assert r['rule']=='CALL'and r['args']==[]and r['formula']==rows[j]['formula']and r['formula']==native(r['parent'],r['export'],r['args'])
check(packet);negative=[]
def bad(name,edit):
 c=copy.deepcopy(packet);edit(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError('bad packet accepted '+name)
bad('postulated P0 premise',lambda c:c['pending_P0_interface'].__setitem__('proof_export','assumeP0'))
bad('reversed required P0',lambda c:c['pending_P0_interface'].__setitem__('direction','actual_to_old'))
bad('new whole PT export',lambda c:c['exports'].__setitem__('whole_PT',0))
bad('invented axiom',lambda c:c['proof'][0].__setitem__('rule','AXIOM'))
bad('wrong domain variance',lambda c:c['proof'][1].__setitem__('export','domain28_toActual'))
bad('wrong support domain',lambda c:c['proof'][2].__setitem__('export','domain27_toFixed'))
bad('wrong source P',lambda c:c['definitions'].__setitem__('ExactUAlignedOldPT1214',actual))
bad('wrong guard conclusion',lambda c:c['proof'][4].__setitem__('formula',F))
bad('forged source proof',lambda c:c['parent_pins'].__setitem__('outer','0'*64))
raw=(json.dumps(packet,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20 and time.monotonic()-start<25
p=H/'native-u-output-pt-alpha-guard-packet.json';assert not p.exists();p.write_bytes(raw)
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'OUTPUT_PT_CLOSED_ALPHA_GUARD_LEAVES_PASS_P0_EXPLICITLY_OPEN','packet_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'closed_exports':5,'terms':len(local),'parent_replay_counts':{k:len(c['templates'])for k,c in cs.items()},'negative_controls':negative,'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
p=H/'native-u-output-pt-alpha-guard-packet-check.json';assert not p.exists();p.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
