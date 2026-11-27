"""Independent Gamma5 filter source/native audit; no producer execution or receipt axioms."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,sys
H=Path(__file__).resolve().parent;W=H.parents[2]
E=W/'lanes/equality-seed/full-q-n-calculus';M=W/'lanes/logical-basis/bb195-metatheory'
START=time.monotonic();MAX=25
CP='bc1a15dfef7872e3eca0e87807df1875917a47d1d1e00988ef31cf876ad2f752'
PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
IP='0a8a8092e79c9e514aba4be2db2b16a768ccac109b3105553a27976b3cacce31'
UP='ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7'
DP='d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148'
XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
SR='1d0a34e0204001aa5f6689d2cc24afcc39f80fd08622e3b8deada05a52e3cb65'
OP='1348ea3f67bc9d010f64f50f75555a95aeb19575f798ed0f39dec4eec697b965'
inputs={}
def read(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*2**20 and hashlib.sha256(raw).hexdigest()==pin
 inputs[str(p.relative_to(W)).replace('\\','/')]={'sha256':pin,'bytes':len(raw)};return raw
# Reuse ONLY independently authored source-recovery prefixes, before any native replay.
p=M/'check-canonical-input-p-gamma5-well-independent.py';s=read(p,SR).decode('utf-8-sig')
marker="\nLP='efc3";assert s.count(marker)==1
src={'__file__':str(p)};exec(compile(s.split(marker)[0],str(p),'exec'),src)
ts=src['ts'];it=src['it'];I=src['I'];N=src['N'];F=src['F'];fv=src['fv']
A=src['FILTER_A'];B=src['FILTER_B'];WA=src['A'];WB=src['B']
assert fv(A)==fv(B)=={1,26,28,29,30}
expected={'RetainedCanonicalFilter':A,'TargetIntermediateFilter':B,'RetainedCanonicalWell':WA,'TargetIntermediateWell':WB,'InputInnerDomainsAlignedGamma5':src['INNER_A'],'UltimateInnerTarget':src['INNER_B'],'CommonCanonicalGamma5':src['COMMON'],'UltimateIntermediateGamma5':src['ULTIMATE'],'IntermediateWholeU':src['OLDU'],'CanonicalC1U9325':src['NEWU']}
C=json.loads(read(E/'native-canonical-u-input-p-gamma5-filter-certificate.json',CP));P=json.loads(read(H/'native-neighborhood-probe-change-certificate.json',PP))
# Independent complete D/Pair/App/Nb decoder, class only; its old replay is not executed.
p=H/'review_c3_cycle_p0_gamma4.py';tree=ast.parse(read(p,OP).decode('utf-8-sig'));cls=next(t for t in tree.body if isinstance(t,ast.ClassDef)and t.name=='Ops');opns={};exec(compile(ast.Module(body=[cls],type_ignores=[]),str(p),'exec'),opns);Ops=opns['Ops']
def shape(c,j,x,y):
 op=Ops(c);_,dx,b=op.allD(j,x);_,dy,b=op.allD(b,y)
 assert op.q(dx)[0]==x+1 and op.q(dy)[0]==y+1
 out,rhs=op.iff(b);inp,excluded=op.both(rhs);ex=op.neg(excluded);nx,ny=op.both(ex)
 op.app(out,30,x,y,4096);op.app(inp,26,x,y,4096)
 op.nb(nx,x,28,4096);op.nb(ny,y,29,4096)
 return {'members':[x,y],'domain_probes':[x+1,y+1],'output_app':out,'source_app':inp,'excluded_pair':ex,'coordinate_tests':[nx,ny],'domains':[dx,dy]}
def source_check(c):
 assert time.monotonic()-START<MAX
 assert len(c['terms'])<=50000
 assert (c['source_U_pin'],c['field_intake_pin'],c['canonical_X0_pin'],c['inner_domain_pin'],c['parent_certificate_sha256'])==(UP,DP,XP,IP,PP)
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 assert len(c['templates'])==98 and c['templates'][:97]==P['templates'] and c['terms'][:len(P['terms'])]==P['terms']
 assert {k:it(c,j)for k,j in c['definitions'].items()}==expected
 root=c['templates'][-1]
 assert c['roots']==[root['name']]==['canonicalInputPGamma5RetainedFilterToIntermediateFilter']
 assert not root['parameters']and not root['guards'] and it(c,root['output'])==I(A,B)
 assert root['endpoint']==len(root['proof'])-1 and len(root['proof'])==15213 and len(root['disequalities'])==109
 assert all(c['terms'][a][0]==c['terms'][b][0]=='NUM'and type(c['terms'][a][1])is type(c['terms'][b][1])is int and c['terms'][a][1]!=c['terms'][b][1]for a,b in root['disequalities'])
 return shape(c,c['definitions']['RetainedCanonicalFilter'],37,38),shape(c,c['definitions']['TargetIntermediateFilter'],32,33)
shapes=source_check(C)
# This unchanged native reader verifies all finite schemas and each actual CALL/MP/GEN.
p=M/'check-native-library-q218.py';tree=ast.parse(read(p,RP).decode('utf-8-sig'));body=[]
for st in tree.body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(p)};exec(compile(ast.Module(body=body,type_ignores=[]),str(p),'exec'),env);replay=env['ns']['replay']
core=E/'review_native_implication_transport.py';read(core,'e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e')
read(M/'native-r-only-library-q218.json','3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36')
neg=[];native_replays=0
if '--source-only' not in sys.argv:
 done,sizes,depths,counts=replay(C);native_replays+=1
 assert len(done)==98 and not counts.get('CODE_ALIAS_R00',0)
def put(c,j):
 tt=c['terms'];index={tuple(t):k for k,t in enumerate(tt)}
 @lru_cache(None)
 def go(v):
  t=ts[v];z=tuple(t)if t[0]in('NUM','VAR')else(t[0],go(t[1]),go(t[2]))
  if z not in index:index[z]=len(tt);tt.append(list(z))
  return index[z]
 return go(j)
def reject(name,edit,native=False):
 global native_replays
 assert time.monotonic()-START<MAX
 b=copy.deepcopy(C);edit(b)
 try:
  if native:native_replays+=1;replay(b)
  else:source_check(b)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):neg.append(name)
 else:raise AssertionError(('accepted corruption',name))
if '--source-only' not in sys.argv:
 for j in(0,54,108):reject('delete guard '+str(j),lambda c,j=j:c['templates'][-1]['disequalities'].pop(j),True)
 reject('open HYP',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'),True)
 def selfmp(c):
  j=next(j for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='MP');c['templates'][-1]['proof'][j]['args'][0]=j
 reject('self-referential MP',selfmp,True)
 def wronggen(c):
  r=next(r for r in c['templates'][-1]['proof']if r['rule']=='GEN');r['args'][0]=put(c,N(26))
 reject('wrong GEN binder',wronggen,True)
 reject('unpaid substitution rule',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','SUBST'),True)
for name,out in [('reverse arrow',I(B,A)),('unconditional filter',B),('whole inner overclaim',I(src['INNER_A'],src['INNER_B'])),('whole Gamma5 overclaim',I(src['COMMON'],src['ULTIMATE'])),('Well instead of filter',I(WA,WB))]:reject(name,lambda c,out=out:c['templates'][-1].__setitem__('output',put(c,out)))
reject('wrong source pin',lambda c:c.__setitem__('source_U_pin','0'*64))
reject('wrong inner domain source',lambda c:c.__setitem__('inner_domain_pin','0'*64))
reject('altered inherited axiom',lambda c:c['templates'][0].__setitem__('output',put(c,F)))
reject('wrong retained source',lambda c:c['definitions'].__setitem__('RetainedCanonicalFilter',put(c,B)))
reject('wrong target source',lambda c:c['definitions'].__setitem__('TargetIntermediateFilter',put(c,A)))
# Independent expanded-shape controls, not only endpoint-id or digest mismatches.
for target in(False,True):
 c=copy.deepcopy(C);op=Ops(c);sh=shapes[int(target)];x,y=sh['members'];tt=c['terms'];index={tuple(t):i for i,t in enumerate(tt)}
 def mk(tag,a,b):
  key=(tag,a,b)
  if key not in index:index[key]=len(tt);tt.append(list(key))
  return index[key]
 def nn(n):return index['NUM',n]
 def ii(a,b):return mk('I',a,b)
 def nott(a):return ii(a,op.f)
 def bothh(a,b):return nott(ii(a,nott(b)))
 def eqv(a,b):return bothh(ii(a,b),ii(b,a))
 def filt(out,inp,excluded,dx=None,dy=None):
  dx=sh['domains'][0]if dx is None else dx;dy=sh['domains'][1]if dy is None else dy
  matrix=eqv(out,bothh(inp,nott(excluded)))
  return mk('Q',nn(x),ii(dx,mk('Q',nn(y),ii(dy,matrix))))
 cases=[('omit second coordinate',filt(sh['output_app'],sh['source_app'],sh['coordinate_tests'][0])),('swap coordinate tests',filt(sh['output_app'],sh['source_app'],bothh(*reversed(sh['coordinate_tests'])))),('swap graph roles',filt(sh['source_app'],sh['output_app'],sh['excluded_pair'])),('drop domain distinction',filt(sh['output_app'],sh['source_app'],sh['excluded_pair'],dy=sh['domains'][0]))]
 for name,j in cases:
  try:shape(c,j,x,y)
  except(AssertionError,KeyError,IndexError):neg.append(('target 'if target else'source ')+name)
  else:raise AssertionError(('shape accepted',name))
assert time.monotonic()-START<MAX
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_GAMMA5_FILTER_PASS'if native_replays else'SOURCE_ONLY_NATIVE_PENDING','certificate_sha256':CP,'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_reader_sha256':SR,'source_only':not bool(native_replays),'native_libraries_replayed':1 if native_replays else 0,'native_replay_attempts_including_negative_controls':native_replays,'templates':98,'root_rows':15213,'guards':109,'serialized_terms':len(C['terms']),'endpoint_definition_ids':[C['definitions']['RetainedCanonicalFilter'],C['definitions']['TargetIntermediateFilter']],'free_labels':[1,26,28,29,30],'expanded_source_shapes':shapes,'negative_controls':neg,'inputs':inputs,'seconds':time.monotonic()-START,'scope':'Exact covariant filter only; whole Gamma5, P/U/X0 and kernel claims excluded. Source recovery prefixes provide statements, not logical premises; all actual98 native templates replayed for PASS.'}
out=H/('canonical-u-input-p-gamma5-filter-source-check.json'if not native_replays else'canonical-u-input-p-gamma5-filter-independent-check.json')
raw=(json.dumps(report,indent=2)+'\n').encode()
with out.open('xb')as f:f.write(raw)
print(raw.decode())
