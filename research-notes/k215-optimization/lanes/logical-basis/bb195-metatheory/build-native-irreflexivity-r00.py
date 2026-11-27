"""Native irreflexivity with one exact, erasable R(0,0)=NUM1 code identity."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
from collections import Counter
import ast,json,hashlib
H=Path(__file__).resolve().parent
parent=H/'native-r-only-library-q218.json';PIN='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'
assert hashlib.sha256(parent.read_bytes()).hexdigest()==PIN
base=json.loads(parent.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
builder=H/'native-atom-alpha.py'
assert hashlib.sha256(builder.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
m=ast.parse(builder.read_text());exec(compile(ast.Module(body=[n for n in m.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(builder),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
@lru_cache(None)
def r00norm(i):
 t=terms[i]
 if t[0] in ('VAR','NUM'):return tuple(t)
 a,b=r00norm(t[1]),r00norm(t[2])
 if t[0]=='R' and a==b==('NUM',0):return ('NUM',1)
 return (t[0],a,b)
def alias(p,out):
 assert not nodes[p][3] and r00norm(nodes[p][2])==r00norm(out)
 return node('CODE_ALIAS_R00',(p,),out)
def export_alias(name,params,p,diseq=()):
 rows=[];seen={}
 def visit(n):
  if n in seen:return seen[n]
  k,args,form,hyps=nodes[n];assert not hyps and k!='HYP'
  if k=='MP':a=[visit(args[0]),visit(args[1])]
  elif k=='GEN':a=[args[0],visit(args[1])]
  elif k=='CODE_ALIAS_R00':a=[visit(args[0])]
  else:a=list(args)
  seen[n]=len(rows);rows.append({'rule':k,'args':a,'formula':form});return seen[n]
 endpoint=visit(p)
 s={'name':name,'parameters':list(params),'guards':[],'disequalities':list(diseq),'output':nodes[p][2],'proof':rows,'endpoint':endpoint};schemas[name]=s;return s

a=T('VAR','nativeIRR','a');raa=R(a,a);r0a=R(ZERO,a);r00=R(ZERO,ZERO);e=E(a,ZERO)
# Raw H3(a,a,0): Raa -> E(a,0) -> R(0,a).
h3=node('H3',(a,a,ZERO),I(raa,I(e,r0a)))
he=hyp(e);hr=hyp(raa)
r0a_proof=mp(mp(h3,hr),he)
r00_proof=mp(mp(ax('H4',a,ZERO,ZERO),he),r0a_proof)
transport=abstract(he,abstract(hr,r00_proof))
assert nodes[transport][2]==I(e,I(raa,r00))
transport_false=alias(transport,I(e,I(raa,F)))
swapped=mp(call('exchange',e,raa,F),transport_false)
# Raa -> Q0 Raa -> Q0(E(a,0)->F) -> F.
paid=call('primitiveMembershipVacuity',a,a,ZERO)
to_qneg=compose(paid,lift(ZERO,swapped))
pointwise=compose(to_qneg,ax('H5',ZERO,a))
assert nodes[pointwise][2]==I(raa,F)
universal=gen(a,pointwise)
basezero=alias(identity(F),I(r00,F))
new=[export_alias('nativeZeroIrreflexivityCodeIdentity',(),basezero),
     export_alias('nativeIrreflexivityPositiveLabel',(a,),pointwise,[[a,ZERO]]),
     export_alias('nativeUniversalIrreflexivityPositiveLabel',(a,),universal,[[a,ZERO]])]
cert={'format':'native-irreflexivity-exact-r00-alias-v1','terms':terms,'templates':base['templates']+new,
 'roots':[s['name'] for s in new],'source_pin':base['source_pin'],'parent_certificate_sha256':PIN,
 'meaning':base['meaning'],'representation_only_alias':'CODE_ALIAS_R00 normalizes only closed R(NUM0,NUM0) to NUM1 and erases to its prior reference.'}
p=H/'native-irreflexivity-r00-certificate.json';assert not p.exists();raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<1048576;p.write_bytes(raw)
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'GENERATED_PENDING_EXACT_ALIAS_REVIEW',
'certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'new_rows':{s['name']:len(s['proof']) for s in new},
'new_rules':dict(Counter(r['rule'] for s in new for r in s['proof'])),
'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'no_new_logical_rule':True}
p=H/'native-irreflexivity-r00-generation.json';assert not p.exists();p.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
