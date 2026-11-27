from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization')
H=ROOT/'lanes/equality-seed/full-q-n-calculus';S=ROOT/'lanes/k-schema/viable-alternative';M=ROOT/'lanes/logical-basis/bb195-metatheory'
start=time.monotonic()
def load(path,pin):
 raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin
 return json.loads(raw)
BASEPIN='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
RPIN='f2a4662f9955d27d91e9d513a55261550c31831c0d07728f3afeb1b0a4f799d6'
TPIN='7d6e3ad7969b887213dcbbad26d792fdf820af6a224ceb5460a3ed7ac602a81a'
XPIN='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
CPIN='32968b6cfcc4972141ecd02636ae3c2d004b4a02dab300dca65abe5e38be700a'
base=load(S/'native-neighborhood-probe-change-certificate.json',BASEPIN);prefix=copy.deepcopy(base)
rc=load(H/'native-actual-c2-range-conversion-certificate.json',RPIN)
tc=load(H/'native-actual-c2-total-conversion-certificate.json',TPIN)
xc=load(S/'x0-full-definition-block-v1.json',XPIN)
cc=load(ROOT/'review/q218-u-integration/native-empty-source-typed-u-constant-map-certificate.json',CPIN)
terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)};schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=M/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
exec(compile(ast.Module(body=[n for n in ast.parse(builder.read_text()).body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
A,AA,B,BB=[T('VAR','funConjunction',v) for v in ('A','AA','B','BB')]
ha=hyp(I(A,AA));hb=hyp(I(B,BB));hh=hyp(AND(A,B))
ap=mp(ha,neg_imp_left(hh));bp=mp(hb,dne(neg_imp_right(hh)))
hn=hyp(I(AA,N(BB)));joined=abstract(hn,mp(mp(hn,ap),bp))
proof=abstract(ha,abstract(hb,abstract(hh,joined)))
expected=I(I(A,AA),I(I(B,BB),I(AND(A,B),AND(AA,BB))))
assert nodes[proof][2]==expected
adapter=export('nativeConjunctionMapForC2',(A,AA,B,BB),proof)
gc={**base,'format':'native-c2-conjunction-adapter-v1','templates':prefix['templates']+[adapter],'roots':[adapter['name']],'parent_certificate_sha256':BASEPIN,'meaning':'Closed native propositional conjunction congruence; no imported Range or Total outputs are assumed.'}
reader=H/'review_native_r00_erasure.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='92919e8e1571540dcc260f45f77c9b74a5223fd472f72a2ea059bcb53d4b7b35'
part=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign) and isinstance(st.targets[0],ast.Tuple):break
 part.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=part,type_ignores=[]),str(reader),'exec'),env)
replay=env['ns']['replay']
certs={'range':rc,'total':tc,'adapter':gc}
verified={}
for alias,c in certs.items():
 assert time.monotonic()-start<25
 assert not any(r['rule']=='CODE_ALIAS_R00' for s in c['templates'] for r in s['proof'])
 done,sizes,depths,counts=replay(c)
 verified[alias]={'sizes':sizes,'depths':depths,'templates':{s['name']:s for s in c['templates']}}
graw=(json.dumps(gc,separators=(',',':'))+'\n').encode();GPIN=hashlib.sha256(graw).hexdigest()
assert len(graw)<3*2**20

# A single concrete linked native proof. Parent proofs are replayed above,
# not replaced by accepted-output assertions. Only their actual exports
# can be called. Formula equality below is structural, with no semantics.
local=[];lix={}
def lt(k,*args):
 item=(k,*args)
 if item not in lix:
  assert len(local)<12000
  lix[item]=len(local);local.append(list(item))
 return lix[item]
def ci(c,i,binding=None):
 binding=binding or {};memo={}
 def go(j):
  if j in binding:return binding[j]
  if j in memo:return memo[j]
  t=c['terms'][j];k=t[0]
  if k in ('I','Q','R','E'):z=lt(k,go(t[1]),go(t[2]))
  else:
   assert k=='NUM',('unbound symbolic variable',t)
   z=lt(*t)
  memo[j]=z;return z
 return go(i)
lf=lt('NUM',1)
def li(a,b):return lt('I',a,b)
def land(a,b):return li(li(a,li(b,lf)),lf)
ro=ci(rc,rc['definitions']['OldFixedRange22X17Y20'])
rn=ci(rc,rc['definitions']['ActualC2Range'])
to=ci(tc,tc['definitions']['OldFixedTotal22X17Y20'])
tn=ci(tc,tc['definitions']['ActualC2Total'])
oldfun=land(ro,to);newfun=land(rn,tn)
assert newfun==ci(xc,13385)

# Source AST free-role check is lexical and not an inference rule.
def old_free_remap(c,i,rename):
 memo={}
 def label(j,bound):
  t=c['terms'][j];assert t[0]=='NUM'
  a=t[1];return lt('NUM',rename.get(a,a) if a not in bound else a)
 def go(j,bound):
  key=(j,bound)
  if key in memo:return memo[key]
  t=c['terms'][j];k=t[0]
  if k=='NUM':assert t[1] in (0,1);z=lt(*t)
  elif k=='I':z=li(go(t[1],bound),go(t[2],bound))
  elif k=='R':z=lt('R',label(t[1],bound),label(t[2],bound))
  else:
   assert k=='Q';q=c['terms'][t[1]];assert q[0]=='NUM'
   z=lt('Q',lt(*q),go(t[2],bound|frozenset((q[1],))))
  memo[key]=z;return z
 return go(i,frozenset())
assert oldfun==old_free_remap(cc,cc['definitions']['Fun_h3_X11_Y12'],{3:22,11:17,12:20})

exports={'range':'oldRange22X17Y20ToActualC2Range','total':'oldTotal22X17Y20ToActualC2Total','adapter':adapter['name']}
pins={'range':RPIN,'total':TPIN,'adapter':GPIN}
def call_output(alias,name,args):
 assert alias in verified and name==exports[alias]
 s=verified[alias]['templates'][name];assert len(args)==len(s['parameters'])
 binding=dict(zip(s['parameters'],args));assert not s['guards']
 for a,b in s['disequalities']:
  u=local[ci(certs[alias],a,binding)];v=local[ci(certs[alias],b,binding)]
  assert u[0]==v[0]=='NUM' and u[1]!=v[1]
 return ci(certs[alias],s['output'],binding)
root_formula=li(oldfun,newfun)
rows=[]
def lcall(alias,args):
 f=call_output(alias,exports[alias],args)
 rows.append({'rule':'CALL','parent':alias,'export':exports[alias],'args':args,'formula':f})
 return len(rows)-1
def lmp(major,minor):
 a=rows[major]['formula'];b=rows[minor]['formula'];assert local[a][0]=='I' and local[a][1]==b
 rows.append({'rule':'MP','args':[major,minor],'formula':local[a][2]})
 return len(rows)-1
p=lcall('adapter',[ro,rn,to,tn]);r=lcall('range',[]);p=lmp(p,r);t=lcall('total',[]);p=lmp(p,t)
assert p==4 and rows[p]['formula']==root_formula
link={'format':'concrete-c2-fun-linked-native-dag-v1','parent_pins':pins,'exports':exports,'terms':local,'proof':rows,'endpoint':4,'output':root_formula,'definitions':{'OldFixedFun22X17Y20':oldfun,'ActualC2Fun':newfun,'OldRange':ro,'ActualRange':rn,'OldTotal':to,'ActualTotal':tn},'full_x0_sha256':XPIN,'actual_fun_source_term':13385,'meaning':'A five-row native CALL/MP composition of three replayed finite parent derivations. This is a linked DAG, not a standalone flattened certificate or a Lean kernel theorem.'}
def checked_link(c):
 assert c['format']==link['format'] and c['parent_pins']==pins and c['exports']==exports
 assert c['terms']==local and c['definitions']==link['definitions']
 assert c['full_x0_sha256']==XPIN and c['actual_fun_source_term']==13385
 checked=[]
 for j,row in enumerate(c['proof']):
  if row['rule']=='CALL':f=call_output(row['parent'],row['export'],row['args'])
  else:
   assert row['rule']=='MP';ma,mi=row['args'];assert 0<=ma<j and 0<=mi<j
   a=checked[ma];b=checked[mi];assert local[a][0]=='I' and local[a][1]==b;f=local[a][2]
  assert f==row['formula'];checked.append(f)
 assert c['endpoint']==len(checked)-1 and checked[c['endpoint']]==c['output']==root_formula
 return True
checked_link(link)
negative=[]
def bad(label,edit):
 c=copy.deepcopy(link);edit(c)
 try:checked_link(c)
 except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError('negative accepted '+label)
bad('wrong Range parent pin',lambda c:c['parent_pins'].__setitem__('range','0'*64))
bad('unreplayed external export',lambda c:c['proof'][1].__setitem__('export','invented'))
bad('reverse Range export',lambda c:c['proof'][1].__setitem__('export','actualC2RangeToOldRange22X17Y20'))
bad('wrong adapter instantiation',lambda c:c['proof'][0]['args'].__setitem__(0,rn))
bad('first MP wrong minor',lambda c:c['proof'][2]['args'].__setitem__(1,0))
bad('last MP wrong minor',lambda c:c['proof'][4]['args'].__setitem__(1,1))
bad('MP forward reference',lambda c:c['proof'][4]['args'].__setitem__(0,4))
bad('new axiom rule',lambda c:c['proof'][3].__setitem__('rule','AXIOM'))
bad('changed actual Fun binding',lambda c:c['definitions'].__setitem__('ActualC2Fun',oldfun))
bad('changed final output',lambda c:c.__setitem__('output',lf))
bad('changed source root',lambda c:c.__setitem__('actual_fun_source_term',13382))
lraw=(json.dumps(link,separators=(',',':'))+'\n').encode();assert len(lraw)<3*2**20
assert time.monotonic()-start<25
destination=Path(__file__).resolve().parent
gp=destination/'native-c2-conjunction-adapter-certificate.json';lp=destination/'native-actual-c2-fun-linked-certificate.json'
assert not gp.exists() and not lp.exists();gp.write_bytes(graw);lp.write_bytes(lraw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'LINKED_NATIVE_DAG_PASS_PENDING_INDEPENDENT_REVIEW','adapter_sha256':GPIN,'adapter_bytes':len(graw),'linked_sha256':hashlib.sha256(lraw).hexdigest(),'linked_bytes':len(lraw),'local_terms':len(local),'linked_rows':len(rows),'actual_fun_source_term':13385,'parent_pins':pins,'negative_controls':negative,'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':link['meaning']}
out=destination/'native-actual-c2-fun-linked-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))

