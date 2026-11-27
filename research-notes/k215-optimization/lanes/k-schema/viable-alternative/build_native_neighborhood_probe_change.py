"""Bounded native proof changing neighborhood probe100 to4096, then genericizing its free endpoints."""
from pathlib import Path
from functools import lru_cache,wraps
from collections import Counter
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory'
p=M/'native-r-only-library-q218.json';PIN='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'
assert hashlib.sha256(p.read_bytes()).hexdigest()==PIN
base=json.loads(p.read_text());prefix=copy.deepcopy(base);terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)};schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=M/'native-atom-alpha.py';assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
exec(compile(ast.Module(body=[n for n in ast.parse(builder.read_text()).body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
driver=H/'build_native_recursive_example.py';assert hashlib.sha256(driver.read_bytes()).hexdigest()=='03b85864995b80f6248d2ae93c03b2bc5b3f4ea2aa587be18bf1f2ce9fddb5b3'
stack=[];trace=[];branches=Counter()
exec(compile(ast.Module(body=[n for n in ast.parse(driver.read_text()).body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(driver),'exec'))
req=M/'build-native-empty-row-supported-well.py'
exec(compile(ast.Module(body=[n for n in ast.parse(req.read_text()).body if isinstance(n,ast.FunctionDef) and n.name=='required'],type_ignores=[]),str(req),'exec'))
start=time.monotonic()
ff=('F',)
def aa(a,b):return ('I',('I',a,('I',b,ff)),ff)
def iff(a,b):return aa(('I',a,b),('I',b,a))
row=iff(('R',6,100),('R',7,100));col=iff(('R',100,6),('R',100,7))
rf,rr=Alpha(row,100,4096);cf,cr=Alpha(col,100,4096)
old=AND(Q(numeral(100),enc(row)),Q(numeral(100),enc(col)))
new=AND(Q(numeral(4096),enc(subst(row,100,4096))),Q(numeral(4096),enc(subst(col,100,4096))))
def intro(a,b):
 h=hyp(I(nodes[a][2],N(nodes[b][2])))
 return abstract(h,mp(mp(h,a),b))
def conjoin_map(a,b,left,right):
 h=hyp(a);p=mp(left,neg_imp_left(h));q=mp(right,dne(neg_imp_right(h)))
 out=abstract(h,intro(p,q));assert nodes[out][2]==I(a,b);return out
forward=conjoin_map(old,new,rf,cf);reverse=conjoin_map(new,old,rr,cr)
literal=[export('literalProbeForward',(),forward,[list(p) for p in sorted(required(forward))]),export('literalProbeReverse',(),reverse,[list(p) for p in sorted(required(reverse))])]
# Role-preserving specialization reversal:6,7 occur only as free endpoint labels;
# prefix95 has neither literal. The resulting generic rows are replayed afresh.
assert not any(t in (['NUM',6],['NUM',7]) for t in prefix['terms'])
x=T('VAR','probeChange','x');y=T('VAR','probeChange','y')
@lru_cache(None)
def generalize(i):
 t=terms[i]
 if t==['NUM',6]:return x
 if t==['NUM',7]:return y
 if t[0] in ('I','Q','R','E'):return T(t[0],generalize(t[1]),generalize(t[2]))
 return i
added=[]
for oldsc,name in zip(literal,['neighborhoodProbe100To4096','neighborhoodProbe4096To100']):
 s=copy.deepcopy(oldsc);s['name']=name;s['parameters']=[x,y];s['output']=generalize(s['output'])
 for field in ('guards','disequalities'):s[field]=[[generalize(a),generalize(b)] for a,b in s[field]]
 for r in s['proof']:
  r['formula']=generalize(r['formula']);a=r['args'];k=r['rule']
  if k=='CALL':r['args']=[a[0],[generalize(t) for t in a[1]],a[2]]
  elif k=='MP':pass
  elif k=='GEN':r['args']=[generalize(a[0]),a[1]]
  elif k=='R8':r['args']=[*[generalize(t) for t in a[:4]],a[4]]
  else:r['args']=[generalize(t) for t in a]
 added.append(s)
cert={**base,'format':'native-neighborhood-probe-change-v1','templates':prefix['templates']+added,'roots':[s['name'] for s in added],'parent_certificate_sha256':PIN,'definitions':{'old_probe':T('NUM',100),'new_probe':T('NUM',4096),'endpoint_x':x,'endpoint_y':y,'Nb100':generalize(old),'Nb4096':generalize(new)},'meaning':'Exact native biconditional direction pair for Nb100(x,y) and Nb4096(x,y), with explicit endpoint/probe disequalities.'}
assert cert['templates'][:95]==prefix['templates'] and cert['terms'][:len(prefix['terms'])]==prefix['terms']
reader=H/'review_native_empty_relation_steps.py';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env)
done,sizes,depths,counts=env['ns']['replay'](cert)
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<1048576
out=H/'native-neighborhood-probe-change-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'GENERIC_NATIVE_REPLAY_PASS_PENDING_INDEPENDENT_REVIEW','parent_sha256':PIN,'certificate_sha256':hashlib.sha256(raw).hexdigest(),'certificate_bytes':len(raw),'templates':len(cert['templates']),'terms':len(terms),'builder_nodes':len(nodes),'seconds':time.monotonic()-start,'roots':{s['name']:{'rows':len(s['proof']),'guards':[[terms[a],terms[b]] for a,b in s['disequalities']],'tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']]} for s in added},'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Probe-alpha ingredient only. No whole Pair/App/P/U/X0 conversion or final graph supplier.'}
out=H/'native-neighborhood-probe-change-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
