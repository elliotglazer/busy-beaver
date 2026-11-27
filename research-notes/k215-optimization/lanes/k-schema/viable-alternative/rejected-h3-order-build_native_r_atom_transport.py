"""Native pointwise R transport leaves; all object-label coincidences allowed."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,json,hashlib
HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
P=HERE/'native-exists-elim-certificate.json'
B=W/'lanes/logical-basis/bb195-metatheory/native-atom-alpha.py'
PARENT='fa7a109b1575b77937553d2f3a84a6f1dcf6ead49aa3792b1da075d6afe04468'
assert hashlib.sha256(P.read_bytes()).hexdigest()==PARENT
assert hashlib.sha256(B.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
base=json.loads(P.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
module=ast.parse(B.read_text())
exec(compile(ast.Module(body=[n for n in module.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(B),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
x,y,a,z=[T('VAR','rAtomTransport',v)for v in['x','y','a','z']]
def h3(i,j,d):
 return node('H3',(i,j,d),I(R(i,d),I(E(i,j),R(j,d))))

def make(kind,forward):
 h=hyp(E(y,x))
 old,new=(x,y) if forward else (y,x)
 e=mp(ax('SYM',y,x),h) if forward else h
 if kind=='First':
  src,tgt=R(old,a),R(new,a);s=hyp(src)
  out=mp(mp(h3(old,new,a),s),e)
 elif kind=='Second':
  src,tgt=R(a,old),R(a,new);s=hyp(src)
  out=mp(mp(ax('H4',old,new,a),e),s)
 else:
  src,tgt=R(old,old),R(new,new);s=hyp(src)
  middle=mp(mp(h3(old,new,old),s),e)
  out=mp(mp(ax('H4',old,new,new),e),middle)
 root=abstract(h,abstract(s,out))
 assert nodes[root][2]==I(E(y,x),I(src,tgt))
 return export('rAtom'+kind+('Forward' if forward else 'Reverse'),(x,y,a)if kind!='Diagonal'else(x,y),root)

added=[make(kind,forward)for kind in ['First','Second','Diagonal']for forward in [True,False]]
v=mem_vac(x,y,z)
assert nodes[v][2]==I(R(x,y),Q(z,R(x,y)))
added.append(export('primitiveMembershipVacuity',(x,y,z),v,[(z,x),(z,y)]))
cert={'format':'finite-native-r-atom-transport-v1','terms':terms,'templates':base['templates']+added,
      'roots':[s['name']for s in added],'parent_certificate_sha256':PARENT,
      'source_pin':base['source_pin'],'meaning':base['meaning']}
data=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(data)<1048576
(HERE/'native-r-atom-transport-certificate.json').write_bytes(data)
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'PRODUCER_TYPED_CLOSED_EXTENSION',
   'certificate_sha256':hashlib.sha256(data).hexdigest(),'certificate_bytes':len(data),
   'parent_certificate_sha256':PARENT,'term_nodes':len(terms),'templates':len(cert['templates']),
   'new_builder_nodes':len(nodes),'added':{s['name']:{'rows':len(s['proof']),'guards':s['guards'],'disequalities':s['disequalities']}for s in added},
   'new_rules':sorted({r['rule']for s in added for r in s['proof']}),
   'scope':'Six unconditional pointwise R transport leaves and exact guarded atomic R vacuity. No substitution rule, alpha freshness assumption, GEN or kernel claim.'}
(HERE/'native-r-atom-transport-generation.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
