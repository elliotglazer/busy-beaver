"""Merge two reviewed finite proof branches by structural term reindexing."""
from pathlib import Path
from copy import deepcopy
from datetime import datetime,timezone
import json,hashlib
HERE=Path(__file__).resolve().parent
BP=HERE/'native-truth-alias-certificate.json'
AP=HERE/'native-alpha-assembly-certificate.json'
BH='f230da7f8192c70e1829a241ae62ac9b2da7b30e3c27f0480d22ef72361f056e'
AH='4b782d298be1a0f7c31545a155bb08e2341a0582b693fe04b959c20ed4d20c30'
assert hashlib.sha256(BP.read_bytes()).hexdigest()==BH
assert hashlib.sha256(AP.read_bytes()).hexdigest()==AH
b=json.loads(BP.read_text());a=json.loads(AP.read_text())
assert len(b['templates'])==89 and len(a['templates'])==79
assert b['templates'][:76]==a['templates'][:76]
assert b['source_pin']==a['source_pin'] and b['meaning']==a['meaning']
terms=deepcopy(b['terms']);ix={tuple(t):i for i,t in enumerate(terms)};mp={}
for i,t in enumerate(a['terms']):
 if t[0] in ('I','Q','R','E'):
  assert t[1]<i and t[2]<i
  nt=(t[0],mp[t[1]],mp[t[2]])
 else:
  assert t[0] in ('VAR','NUM')
  nt=tuple(t)
 if nt not in ix:ix[nt]=len(terms);terms.append(list(nt))
 mp[i]=ix[nt]
added=[]
for old in a['templates'][76:]:
 s=deepcopy(old);s['parameters']=[mp[x]for x in old['parameters']]
 assert not s['guards'] and not s['disequalities']
 s['output']=mp[old['output']]
 for row in s['proof']:
  row['formula']=mp[row['formula']];rule=row['rule'];args=row['args']
  if rule=='CALL':
   assert not args[2]
   row['args']=[args[0],[mp[x]for x in args[1]],args[2]]
  elif rule in ('H2','H5','H6'):row['args']=[mp[x]for x in args]
  else:assert rule=='MP'
 added.append(s)
cert={'format':'finite-native-r-only-local-library-v1','terms':terms,'templates':b['templates']+added,
 'roots':b['roots']+a['roots'],'parent_certificate_sha256':BH,'merged_branch_sha256':AH,
 'source_pin':b['source_pin'],'meaning':b['meaning']}
assert len({s['name']for s in cert['templates']})==92
assert cert['templates'][:89]==b['templates'] and cert['terms'][:len(b['terms'])]==b['terms']
data=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(data)<1048576
(HERE/'native-r-only-local-library.json').write_bytes(data)
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'STRUCTURAL_MERGE_AWAITING_REPLAY',
 'certificate_sha256':hashlib.sha256(data).hexdigest(),'certificate_bytes':len(data),
 'templates':len(cert['templates']),'term_nodes':len(terms),'parent89_sha256':BH,'branch79_sha256':AH,
 'added':[s['name']for s in added],'mapping79_terms_to_library':[mp[i]for i in range(len(mp))],
 'scope':'Only structural term reindexing in three existing checked templates. No new proof or altered statement. Independent merged replay still required.'}
(HERE/'native-r-only-local-library-merge.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps({k:v for k,v in r.items()if k!='mapping79_terms_to_library'}))
