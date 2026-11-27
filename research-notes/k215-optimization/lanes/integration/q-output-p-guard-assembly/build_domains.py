"""Two exact paid domain arrows for the enclosing output-P assembly."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
PIN={
 'domain':('lanes/q-machine/viable-alternative/native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
 'ops':('lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'),
 'intake':('lanes/integration/q-canonical-input-p-enclosing/enclosing-output-p-intake.json','2be21faced617af54569fff9584de5d31241d98400f58a3d39c558d334b7f2aa'),
 'checker':('lanes/logical-basis/bb195-metatheory/check-native-library-q218.py','b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'),
 'reader':('lanes/equality-seed/full-q-n-calculus/review_native_implication_transport.py','e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'),
 'base':('lanes/logical-basis/bb195-metatheory/native-r-only-library-q218.json','3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'),
 'source':('lanes/k-schema/viable-alternative/q218-logical-delta-audit.json','a2583eccf6b374f3a90bdde22216e2d537fa88e3efe3bd3b72fb30829b8fcc29')}
D={}
for key,(name,pin)in PIN.items():
 p=W/name;raw=p.read_bytes();assert len(raw)<3*1048576 and sha(p)==pin
 if p.suffix=='.json':D[key]=json.loads(raw);assert len(D[key].get('terms',[]))<50000
cp=W/PIN['checker'][0];body=[]
for s in ast.parse(cp.read_text()).body:
 if isinstance(s,ast.Assign)and isinstance(s.targets[0],ast.Tuple):break
 body.append(s)
e={'__file__':str(cp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(cp),'exec'),e)
proved={};metrics={}
for k in ['domain','ops']:
 t=time.monotonic();proved[k],_,_,counts=e['ns']['replay'](D[k]);assert not counts.get('CODE_ALIAS_R00',0)
 metrics[k]={'templates':len(proved[k]),'seconds':time.monotonic()-t}
results=[]
for row,old,new in [(28,34,29),(29,35,30)]:
 ts=[];pool={}
 def mk(*t):
  if t not in pool:assert len(ts)<50000;pool[t]=len(ts);ts.append(t)
  return pool[t]
 N=lambda n:mk('NUM',n);I=lambda a,b:mk('I',a,b);Q=lambda n,b:mk('Q',N(n),b);R=lambda a,b:mk('R',N(a),N(b))
 DM=lambda r,p:Q(p,I(R(1,p),R(r,p)))
 src,mid,dst=DM(row,old),DM(row,2),DM(row,new);guard_instances=[]
 def formula(parent,name,args,record=False):
  assert parent in proved and name in({'domainFreshToProbe2','domainProbe2ToFresh'}if parent=='domain'else{'composition'})
  lib=D[parent];s=proved[parent][name];assert not s['guards']and len(args)==len(s['parameters'])
  mapping=dict(zip(s['parameters'],args))
  @lru_cache(None)
  def go(j):
   if j in mapping:return mapping[j]
   t=lib['terms'][j]
   if t[0]=='NUM':return mk(*t)
   assert t[0]in('I','Q','R','E');return mk(t[0],go(t[1]),go(t[2]))
  gs=[]
  for a,b in s['disequalities']:
   a,b=ts[go(a)],ts[go(b)];assert a[0]==b[0]=='NUM'and a[1]!=b[1];gs.append([a[1],b[1]])
  if parent=='domain':assert len(gs)==5
  if record:guard_instances.append({'parent':parent,'export':name,'guards':gs})
  return go(s['output'])
 rows=[]
 def call(p,n,args):rows.append({'rule':'CALL','parent':p,'export':n,'args':args,'formula':formula(p,n,args,True)});return len(rows)-1
 def mp(a,b):
  t=ts[rows[a]['formula']];assert t[0]=='I'and t[1]==rows[b]['formula'];rows.append({'rule':'MP','args':[a,b],'formula':t[2]});return len(rows)-1
 a=call('domain','domainFreshToProbe2',[N(row),N(old)]);b=call('domain','domainProbe2ToFresh',[N(row),N(new)])
 assert rows[a]['formula']==I(src,mid)and rows[b]['formula']==I(mid,dst)
 end=mp(mp(call('ops','composition',[src,mid,dst]),a),b);assert rows[end]['formula']==I(src,dst)
 # Import only the exact intake domain arrow for comparison.
 @lru_cache(None)
 def intake(j):
  t=D['intake']['terms'][j];return mk(*t)if t[0]=='NUM'else mk(t[0],intake(t[1]),intake(t[2]))
 expected=intake(D['intake']['definitions'][('row_domain_contravariant_required' if row==28 else 'support_domain_contravariant_required')]);assert expected==I(src,dst)
 cert={'format':'enclosing-output-p-domain-linked-v1','export':f'canonicalOutputPRetainedDomain{row}ToIntermediateProbe','terms':[list(t)for t in ts],'parent_pins':{k:PIN[k][1]for k in ['domain','ops']},'parent_files':{k:PIN[k][0]for k in ['domain','ops']},'source_intake_sha256':PIN['intake'][1],'source_positions':{'row':row,'retained_probe':old,'middle_probe':2,'intermediate_probe':new},'definitions':{'RetainedDomain':src,'Probe2Domain':mid,'IntermediateDomain':dst},'proof':rows,'endpoint':end,'output':expected,'scope':'Exact contravariant domain implication for enclosing output-P. No full P or kernel theorem.'}
 def check(c):
  assert c['parent_pins']==cert['parent_pins']and c['parent_files']==cert['parent_files']and c['source_intake_sha256']==PIN['intake'][1]
  assert c['source_positions']==cert['source_positions']and c['definitions']==cert['definitions']and c['terms']==cert['terms']
  vals=[]
  for j,r in enumerate(c['proof']):
   if r['rule']=='CALL':v=formula(r['parent'],r['export'],r['args'])
   else:
    assert r['rule']=='MP';x,y=r['args'];assert type(x)is type(y)is int and 0<=x<j and 0<=y<j
    t=ts[vals[x]];assert t[0]=='I'and t[1]==vals[y];v=t[2]
   assert v==r['formula'];vals.append(v)
  assert c['endpoint']==len(vals)-1 and vals[-1]==c['output']==expected
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(cert['terms'])<50000
 out=HERE/f'native-domain{row}-linked-certificate.json';assert not out.exists();out.write_bytes(raw);saved=json.loads(out.read_bytes());check(saved)
 negatives=[]
 for label,edit in [('forged parent',lambda q:q['parent_pins'].__setitem__('domain','0'*64)),('unproved substitution',lambda q:q['proof'][0].__setitem__('rule','SUBST')),('future premise',lambda q:q['proof'][3]['args'].__setitem__(0,3)),('wrong target',lambda q:q.__setitem__('output',src)),('probe guard violation',lambda q:q['proof'][0]['args'].__setitem__(1,N(1)))]:
  bad=copy.deepcopy(saved);edit(bad)
  try:check(bad)
  except(AssertionError,KeyError,TypeError,IndexError,ValueError):negatives.append(label)
  else:raise AssertionError(label)
 results.append({'path':str(out.relative_to(W)).replace('\\','/'),'sha256':sha(out),'export':cert['export'],'bytes':len(raw),'terms':len(cert['terms']),'rows':len(rows),'guard_instances':guard_instances,'negative_controls':negatives})
assert time.monotonic()-START<25
report={'status':'EXACT_OUTPUT_P_DOMAIN28_AND_DOMAIN29_PASS_PENDING_REVIEW','producer_sha256':sha(Path(__file__)),'source_intake_sha256':PIN['intake'][1],'native_replays':metrics,'results':results,'seconds':time.monotonic()-START,'scope':'Only the two exact domain conversions; P0 is not assumed and no guarded full-P result is claimed.'}
p=HERE/'domains-generation.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8');print(json.dumps(report,indent=2))
