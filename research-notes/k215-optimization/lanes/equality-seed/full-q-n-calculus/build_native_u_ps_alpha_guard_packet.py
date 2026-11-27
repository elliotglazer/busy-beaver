from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization')
H=ROOT/'lanes/equality-seed/full-q-n-calculus';Q=ROOT/'lanes/q-machine/viable-alternative';S=ROOT/'lanes/k-schema/viable-alternative'
start=time.monotonic()
def load(p,h):
 raw=p.read_bytes();assert len(raw)<3*2**20 and hashlib.sha256(raw).hexdigest()==h
 return json.loads(raw)
spec={
'outer':(H/'native-u-ps-whole-p-outer-reverse-certificate.json','ace9325f41f6e80a8a3e1d5ab390a7fd94f5c2231a6bac4d60beebae04eae6a2'),
'subset':(H/'native-u-ps-subset-forward-certificate.json','b33cf0995286fa97dfa4d4dbea87e94be35fd0a975b92a486c8216d8da296637'),
'well':(H/'native-c2-shared-well26support27-v2-certificate.json','1bc77186dd6c655491d1b33eb90f9d4b963809fbbcfef419d21a8a2117f60597'),
'domains':(Q/'native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089')}
cs={k:load(*v) for k,v in spec.items()}
u=load(Q/'native-old-u-four-outer-linked-certificate.json','d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535')
xc=load(S/'x0-full-definition-block-v1.json','07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f')
reader=H/'review_native_r00_erasure.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='92919e8e1571540dcc260f45f77c9b74a5223fd472f72a2ea059bcb53d4b7b35'
prefix=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 prefix.append(st)
e={'__file__':str(reader)};exec(compile(ast.Module(body=prefix,type_ignores=[]),str(reader),'exec'),e);replay=e['ns']['replay']
for c in cs.values():
 assert not any(r['rule']=='CODE_ALIAS_R00' for s in c['templates'] for r in s['proof'])
 replay(c)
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
  else:assert a[0] in ('R','E','I','Q');z=t(a[0],go(a[1]),go(a[2]))
  memo[i]=z;return z
 return go(j)
schemas={k:{s['name']:s for s in c['templates']} for k,c in cs.items()}
def native(k,name,args=()):
 s=schemas[k][name];assert len(s['parameters'])==len(args) and not s['guards']
 bd=dict(zip(s['parameters'],args))
 for a,b in s['disequalities']:
  x,y=local[ci(cs[k],a,bd)],local[ci(cs[k],b,bd)]
  assert x[0]==y[0]=='NUM' and x[1]!=y[1]
 return ci(cs[k],s['output'],bd)
old=ci(u,u['definitions']['AlignedOldPS'])
assert old==ci(cs['outer'],cs['outer']['definitions']['AlignedOldPS1163'])
aligned=ci(cs['outer'],cs['outer']['definitions']['MatrixAlignedOldPS26_27']);actual=ci(xc,12236)
def pparts(j,labels):
 ds=[]
 for v in labels:
  q=local[j];assert q[0]=='Q' and local[q[1]]==['NUM',v]
  a=local[q[2]];assert a[0]=='I';ds.append(a[1]);j=a[2]
 a=local[j];assert a[0]=='I';well,j=a[1:]
 a=local[j];assert a[0]=='I';sub,p0=a[1:]
 return ds+[well,sub,p0]
assert pparts(old,(17,20))[-1]!=ci(xc,12230)
op=pparts(aligned,(26,27));np=pparts(actual,(26,27))
assert op[-1]==ci(cs['outer'],cs['outer']['definitions']['CommonCaptureSafeP0'])
assert np[-1]==ci(xc,12230) and np[2]==ci(xc,9850) and np[3]==ci(xc,11495)
rows=[];exports={}
def call(k,name,label,expected):
 f=native(k,name);assert f==expected
 exports[label]=len(rows);rows.append({'rule':'CALL','parent':k,'export':name,'args':[],'formula':f})
call('outer','deepPSAligned26_27ToOld17_20','paid_outer_reverse',t('I',aligned,old))
call('domains','domain26_toActual','domain26_forward',t('I',op[0],np[0]))
call('domains','domain27_toActual','domain27_forward',t('I',op[1],np[1]))
call('well','oldWell26Support27ToActual9850','well_forward',t('I',op[2],np[2]))
call('subset','oldDeepPSSubsetToActual11495','subset_forward',t('I',op[3],np[3]))
pins={a:v[1] for a,v in spec.items()}
packet={'format':'deep-ps-closed-alpha-guard-leaves-v1','parent_pins':pins,'terms':local,'proof':rows,'exports':exports,
'definitions':{'ExactUAlignedOldPS1163':old,'MatrixAlignedOldPS26_27':aligned,'ActualPS12236':actual,'old_guard_fields':op,'actual_guard_fields':np},
'pending_P0_interface':{'actual_source_term':12230,'old_common_formula':op[-1],'direction':'actual_to_old','proof_export':None},
'meaning':'Five actual closed native leaves only: reverse old-PS outer alpha and four old-to-actual guards. No P0 implication, full PS implication, assumption slot, or U theorem is exported.'}
def check(c):
 assert c['parent_pins']==pins and c['terms']==local and c['definitions']==packet['definitions']
 assert c['pending_P0_interface']==packet['pending_P0_interface'] and c['exports']==exports
 assert len(c['proof'])==5
 for j,r in enumerate(c['proof']):
  assert r['rule']=='CALL' and r['args']==[] and r['formula']==rows[j]['formula']
  assert r['formula']==native(r['parent'],r['export'],r['args'])
check(packet);negative=[]
def bad(name,edit):
 c=copy.deepcopy(packet);edit(c)
 try:check(c)
 except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError('bad packet accepted '+name)
bad('postulated P0 premise',lambda c:c['pending_P0_interface'].__setitem__('proof_export','assumeP0'))
bad('reversed required P0',lambda c:c['pending_P0_interface'].__setitem__('direction','old_to_actual'))
bad('new final PS export',lambda c:c['exports'].__setitem__('whole_PS',0))
bad('invented axiom',lambda c:c['proof'][0].__setitem__('rule','AXIOM'))
bad('wrong Well variance',lambda c:c['proof'][3].__setitem__('export','actual9850ToOldWell26Support27'))
bad('wrong domain',lambda c:c['proof'][1].__setitem__('export','domain24_toActual'))
bad('wrong source P',lambda c:c['definitions'].__setitem__('ExactUAlignedOldPS1163',actual))
bad('wrong guard conclusion',lambda c:c['proof'][4].__setitem__('formula',t('NUM',1)))
bad('forged source proof',lambda c:c['parent_pins'].__setitem__('outer','0'*64))
raw=(json.dumps(packet,separators=(',',':'))+'\n').encode()
assert len(raw)<3*2**20 and time.monotonic()-start<25
dest=Path(__file__).resolve().parent
p=dest/'native-u-ps-alpha-guard-packet.json';assert not p.exists();p.write_bytes(raw)
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'CLOSED_ALPHA_GUARD_LEAVES_PASS_P0_EXPLICITLY_OPEN','packet_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'closed_exports':5,'terms':len(local),'parent_replay_counts':{k:len(c['templates']) for k,c in cs.items()},'negative_controls':negative,'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
p=dest/'native-u-ps-alpha-guard-packet-check.json';assert not p.exists();p.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))

