"""One exact enclosing input-P Subset implication; bounded native generation."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import ast,copy,hashlib,json,time,traceback
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
E=W/'lanes/equality-seed/full-q-n-calculus';M=W/'lanes/logical-basis/bb195-metatheory'
OUT=HERE/'native-input-p-subset-certificate.json';REC=HERE/'generation.json';assert not OUT.exists()and not REC.exists()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
SEED=E/'build_native_canonical_u_input_p_gamma5_outer.py'
assert sha(SEED)=='b0d0d563f1859a16d02c91278b51c6a9fdec601ad69f34e8fb83bddfc5c84fca'
report={'utc':datetime.now(timezone.utc).isoformat(),'producer_sha256':sha(Path(__file__)),'generator_seed_sha256':sha(SEED)}
try:
 text=SEED.read_text();cut='\nstart=time.monotonic();out=None;error=None';assert text.count(cut)==1
 g={'__file__':str(SEED)};exec(compile(text.split(cut)[0],str(SEED),'exec'),g);g['start']=START
 im,an,sub=g['impa'],g['anda'],g['subst'];AI=lambda a,b:('I',a,b);AF=('F',)
 cp,mp=g['cp'],g['midparts'];A=mp[5];B=sub(sub(cp[5],31,26),32,27)
 assert cp[5]==g['parse'](g['x'],7117)and A==g['parse'](g['d'],408)
 assert g['MIDP']==g['parse'](g['d'],1842)
 INTAKE=W/'lanes/integration/q-canonical-input-p-enclosing/enclosing-input-p-intake.json'
 assert sha(INTAKE)=='26c524f2f972c11b5bf4c5863bd69750dd720f1d706d95e4e3e584d05a84bdb4'
 intake=json.loads(INTAKE.read_bytes());assert g['parse'](intake,intake['definitions']['subset_contravariant_required'])==AI(A,B)
 pos=9457;assert g['x']['roots']['X0Composition_X17']==pos
 for side in intake['source_path_to_canonical_u']:
  assert side in(1,2)and g['x']['terms'][pos][0]in('I','Q');pos=g['x']['terms'][pos][side]
 assert pos==9325
 assert g['fv'](A)==g['fv'](B)=={1,26,29}
 # Parse every expanded App and its Pair/neighbor structure, preserving ambient29.
 def neg(j):a,b=im(j);assert b==AF;return a
 def iff(j):a,b=an(j);x,y=im(a);assert im(b)==(y,x);return x,y
 def dom(j,row):
  assert j[0]=='Q';probe=j[1];assert probe not in(1,row)
  assert j[2]==AI(('R',1,probe),('R',row,probe))
 def alld(j):
  assert j[0]=='Q';v=j[1];d,b=im(j[2]);dom(d,v);return v,b
 def exd(j):
  q=neg(j);assert q[0]=='Q';v=q[1];d,b=an(neg(q[2]));dom(d,v);return v,b
 def nb(j,x,y):
  a,b=an(j);assert a[:2]==b[:2]==('Q',4096)and 4096 not in(x,y)
  assert iff(a[2])==( ('R',x,4096),('R',y,4096) )
  assert iff(b[2])==( ('R',4096,x),('R',4096,y) )
 def sing(j,x,s):
  v,b=alld(j);assert v not in(1,x,s);a,b=iff(b);assert a==('R',s,v);nb(b,v,x)
 def dbl(j,x,y,s):
  v,b=alld(j);assert v not in(1,x,y,s);a,b=iff(b);assert a==('R',s,v);n,b=im(b);nb(neg(n),v,x);nb(b,v,y)
 def pair(j,x,y,p):
  s,j=exd(j);t,j=exd(j);assert s!=t and not({s,t}&{1,x,y,p});a,b=an(j);b,c=an(b);sing(a,x,s);dbl(b,x,y,t);dbl(c,s,t,p)
 def app(j,row,x,y):
  p,b=exd(j);assert p not in(1,row,x,y);a,b=an(b);assert a==('R',row,p);pair(b,x,y,p)
 def subset(j,expected):
  x,b=alld(j);y,b=alld(b);assert(x,y)==expected and len({1,26,29,x,y})==5
  a,b=im(b);app(a,26,x,y);app(b,29,x,y)
 subset(A,(28,4097));subset(B,(33,34))
 oldT,oldnode=g['T'],g['node']
 def cappedT(*a):
  assert time.monotonic()-START<18 and len(g['terms'])<50000
  return oldT(*a)
 def cappednode(*a):
  assert time.monotonic()-START<18 and len(g['nodes'])<50000
  return oldnode(*a)
 g['T']=cappedT;g['node']=cappednode
 proof=g['align_one'](A,B);output=g['I'](g['enc'](A),g['enc'](B))
 assert g['nodes'][proof][2]==output and not g['nodes'][proof][3]
 name='canonicalInputPIntermediateSubsetToRetainedCanonical'
 root=g['export'](name,(),proof,[list(x)for x in sorted(g['required'](proof))])
 definitions={'InputIntermediateSubset408':g['enc'](A),'OutputRetainedCanonicalSubset7117':g['enc'](B),'OriginalCanonicalSubset7117':g['enc'](cp[5]),'CanonicalInputP8084':g['enc'](g['CANP']),'IntermediateInputP1842':g['enc'](g['MIDP'])}
 cert={**g['base'],'format':'native-canonical-input-p-enclosing-subset-v1','templates':g['prefix']['templates']+[root],'roots':[name],'definitions':definitions,'canonical_X0_pin':g['XPIN'],'source_U_pin':g['UPIN'],'field_intake_pin':g['DPIN'],'source_intake_sha256':sha(INTAKE),'parent_certificate_sha256':g['PIN'],'source_positions':{'canonical_input_p':8084,'intermediate_input_p':1842,'original_canonical_subset':7117,'intermediate_subset':408,'selected_substitutions':[[31,26],[32,27]],'input_member_binders':[28,4097],'output_member_binders':[33,34],'free_labels':[1,26,29]},'meaning':'Closed exact native implication from literal intermediateSubset408 to canonicalSubset7117 after31-to26 and32-to27 capture-safe source substitution. The tested relation26 remains a subset of free ambient relation29. Both directions inside each expanded App/Pair comparison and all typed member domains are retained.','scope':'One contravariant enclosing input-P Subset leaf only. No full P0/P/U/X0, machine or kernel theorem.'}
 assert len(cert['terms'])<50000
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
 with OUT.open('xb')as f:f.write(raw)
 saved=json.loads(OUT.read_bytes());assert saved['templates'][:97]==g['prefix']['templates']and saved['terms'][:len(g['prefix']['terms'])]==g['prefix']['terms']
 assert not root['parameters']and not root['guards']
 assert all(saved['terms'][x][0]==saved['terms'][y][0]=='NUM'and saved['terms'][x][1]!=saved['terms'][y][1]for x,y in root['disequalities'])
 CHECKER=M/'check-native-library-q218.py';assert sha(CHECKER)=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
 setup=[]
 for s in ast.parse(CHECKER.read_text()).body:
  if isinstance(s,ast.Assign)and isinstance(s.targets[0],ast.Tuple):break
  setup.append(s)
 env={'__file__':str(CHECKER)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(CHECKER),'exec'),env);replay=env['ns']['replay']
 t=time.monotonic();done,sz,depths,counts=replay(saved);replay_seconds=time.monotonic()-t
 assert len(done)==98 and not counts.get('CODE_ALIAS_R00',0)
 negative=[]
 def reject(label,edit):
  bad=copy.deepcopy(saved);edit(bad)
  try:replay(bad)
  except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
  else:raise AssertionError(('native corruption accepted',label))
 reject('deleted actual first native guard',lambda c:c['templates'][-1]['disequalities'].pop(0))
 reject('deleted actual last native guard',lambda c:c['templates'][-1]['disequalities'].pop())
 reject('unconditional output overclaim',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['OutputRetainedCanonicalSubset7117']))
 mi=next(i for i,r in enumerate(root['proof'])if r['rule']=='MP')
 reject('future MP premise',lambda c:c['templates'][-1]['proof'][mi]['args'].__setitem__(0,mi))
 reject('invented raw SUBST rule',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','SUBST'))
 # These are source checks, not claimed as native proof mutations.
 try:subset(A,(28,29))
 except AssertionError:negative.append('capture-prone target member29')
 else:raise AssertionError('ambient29 capture accepted')
 assert time.monotonic()-START<25
 report.update(status='SUBSET_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW',certificate=OUT.name,certificate_sha256=hashlib.sha256(raw).hexdigest(),export=name,bytes=len(raw),terms=len(cert['terms']),root_rows=len(root['proof']),guards=len(root['disequalities']),free_labels=[1,26,29],native_templates_replayed=len(done),parent_certificate_sha256=g['PIN'],source_intake_sha256=sha(INTAKE),negative_controls=negative,alignment_steps=dict(g['steps']),replay_seconds=replay_seconds,seconds=time.monotonic()-START,scope=cert['scope'])
except(AssertionError,RecursionError,MemoryError)as err:
 report.update(status='BOUNDED_STOP_NOT_ACCEPTED',error_type=type(err).__name__,error=str(err),trace=[(x.name,x.lineno)for x in traceback.extract_tb(err.__traceback__)[-6:]],seconds=time.monotonic()-START,candidate_saved=OUT.exists())
assert time.monotonic()-START<25
with REC.open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps(report,indent=2))
