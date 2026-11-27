"""Finite seriality and self-instantiation assembly; no new native rule."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,json,hashlib
HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
P=HERE/'native-r-only-local-library.json'
B=W/'lanes/logical-basis/bb195-metatheory/native-atom-alpha.py'
PARENT='89932d741645a2add40089d7e10039f0d08b498d9441a0e5c617f74a777444f0'
assert hashlib.sha256(P.read_bytes()).hexdigest()==PARENT
assert hashlib.sha256(B.read_bytes()).hexdigest()=='903964497198d751e46b9713f073b5d3e7431f8abd6f274671bd614695302c8f'
base=json.loads(P.read_text());terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)}
schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
module=ast.parse(B.read_text())
exec(compile(ast.Module(body=[n for n in module.body if isinstance(n,ast.FunctionDef)],type_ignores=[]),str(B),'exec'))
F=T('NUM',1);ZERO=T('NUM',0)
x,a=[T('VAR','nativeUniversalInstance',v)for v in['x','a']]
hf=hyp(F);ef=abstract(hf,explode(hf,N(E(x,x))))
assert not nodes[ef][3]
qef=gen(x,ef)
qa=hyp(Q(x,a));qna=hyp(Q(x,N(a)))
qfalse=forall_mp(x,qa,qna)
qne=forall_mp(x,qfalse,qef)
absurd=mp(ax('H5',x,x),qne)
serial=abstract(qa,abstract(qna,absurd))
assert nodes[serial][2]==I(Q(x,a),EX(x,a))
added=[export('universalSeriality',(x,a),serial)]

v=hyp(I(Q(x,a),Q(x,Q(x,a))));qa=hyp(Q(x,a))
qqa=mp(v,qa);exqa=mp(call('universalSeriality',x,Q(x,a)),qqa)
aout=mp(ax('H1',x,a),exqa)
selfinst=abstract(v,abstract(qa,aout))
assert nodes[selfinst][2]==I(I(Q(x,a),Q(x,Q(x,a))),I(Q(x,a),a))
added.append(export('universalSelfInstanceFromVacuity',(x,a),selfinst))
cert={'format':'finite-native-universal-instance-v1','terms':terms,'templates':base['templates']+added,
 'roots':[s['name']for s in added],'parent_certificate_sha256':PARENT,'source_pin':base['source_pin'],'meaning':base['meaning']}
data=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(data)<1048576
(HERE/'native-universal-instance-certificate.json').write_bytes(data)
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'PRODUCER_TYPED_CLOSED_EXTENSION',
 'certificate_sha256':hashlib.sha256(data).hexdigest(),'certificate_bytes':len(data),
 'templates':len(cert['templates']),'term_nodes':len(terms),'parent_sha256':PARENT,
 'root_rows':{s['name']:len(s['proof'])for s in added},'new_rules':sorted({r['rule']for s in added for r in s['proof']}),
 'scope':'Seriality and explicit-vacuity self-instance. Generic self-instantiation is not assumed without its actual Vac proof.'}
(HERE/'native-universal-instance-generation.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
