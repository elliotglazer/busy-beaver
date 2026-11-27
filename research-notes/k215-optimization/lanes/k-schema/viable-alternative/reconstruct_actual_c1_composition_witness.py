"""Checked finite relabel reconstruction of the entire actual composition witness."""
from pathlib import Path
from datetime import datetime,timezone
from collections import Counter
import json,hashlib,copy,time
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';START=time.monotonic()
OP='e9215ffe5323431d63b80a01915a2b6bc904a9f2ac8994e7d7a7feba66756bca';PP='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36'
def load(p,pin):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
old=load(W/'review/q218-u-integration/native-empty-source-typed-u-composition-certificate.json',OP);parent=load(M/'native-r-only-library-q218.json',PP)
terms=copy.deepcopy(parent['terms']);pool={tuple(t):i for i,t in enumerate(terms)};generic={s['name']:s for s in parent['templates']}
assert sorted({t[1]for t in parent['terms']if t[0]=='NUM'})==[0,1]
assert old['terms'][:len(terms)]==terms
pairs=[(11,17),(34,19),(12,21),(31,23),(32,25),(3,27),(14,28)];sigma={}
for a,b in pairs:assert a not in sigma and b not in sigma and a not in (0,1) and b not in (0,1);sigma[a]=b;sigma[b]=a
assert len(set(sigma.values()))==len(sigma)
def intern(t):
 key=tuple(t)
 if key not in pool:
  assert len(terms)<50000;pool[key]=len(terms);terms.append(list(t))
 return pool[key]
mp=[]
for j,t in enumerate(old['terms']):
 assert time.monotonic()-START<25
 if t[0]=='NUM':assert type(t[1])is int;out=intern(['NUM',sigma.get(t[1],t[1])])
 elif t[0]=='VAR':out=intern(t)
 else:assert t[0]in('I','R','E','Q') and t[1]<j and t[2]<j;out=intern([t[0],mp[t[1]],mp[t[2]]])
 mp.append(out)
assert mp[:len(parent['terms'])]==list(range(len(parent['terms'])))
name_map={}
for s in old['templates']:
 name=s['name']
 if name in generic:assert s==generic[name];name_map[name]=name
 else:name_map[name]='c1Coordinates_'+name
assert len(set(name_map.values()))==len(name_map)
new=[]
for s in old['templates']:
 if s['name']in generic:continue
 out=copy.deepcopy(s);out['name']=name_map[s['name']];out['parameters']=[mp[j]for j in s['parameters']];out['guards']=[[mp[j]for j in g]for g in s['guards']];out['disequalities']=[[mp[j]for j in g]for g in s['disequalities']];out['output']=mp[s['output']]
 for r,oldr in zip(out['proof'],s['proof']):
  k=oldr['rule'];args=oldr['args'];r['formula']=mp[oldr['formula']]
  if k in ('MP','CODE_ALIAS_R00'):r['args']=copy.deepcopy(args)
  elif k=='GEN':r['args']=[mp[args[0]],args[1]]
  elif k=='CALL':
   assert len(args)==3;r['args']=[name_map[args[0]],[mp[j]for j in args[1]],copy.deepcopy(args[2])]
  elif k=='R8':
   assert len(args)==5;r['args']=[*[mp[j]for j in args[:4]],copy.deepcopy(args[4])]
  else:
   assert k in ('R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218');r['args']=[mp[j]for j in args]
 new.append(out)
assert len(new)==49
root=name_map[old['roots'][0]]
cert={'format':'native-c1-whole-witness-coordinate-reconstruction-v1','terms':terms,'templates':copy.deepcopy(parent['templates'])+new,'roots':[root],'parent_certificate_sha256':PP,'source_witness_sha256':OP,'coordinate_transpositions':pairs,'descendant_name_map':{k:v for k,v in name_map.items()if k!=v},'definitions':{k:mp[v]for k,v in old['definitions'].items()},'meaning':'Entire actual composition witness reconstructed and checked at external X17/Y19/Z21/f23/g25 and bound row27/support28. Internal old labels follow the same finite permutation. This is not yet the hygienic full-X0 composition clause.'}
reader=H/'review_native_empty_relation_steps.py';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);done,sizes,depths,counts=env['ns']['replay'](cert)
sc=done[root];guards=[]
for a,b in sc['disequalities']:
 assert terms[a][0]==terms[b][0]=='NUM' and type(terms[a][1])is int and type(terms[b][1])is int and terms[a][1]!=terms[b][1];guards.append([terms[a][1],terms[b][1]])
assert not(sc['parameters']or sc['guards'])
assert time.monotonic()-START<25
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3145728
out=H/'native-c1-whole-witness-coordinate-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'WHOLE_WITNESS_COORDINATE_RECONSTRUCTION_REPLAY_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'source_witness_sha256':OP,'parent_sha256':PP,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'bytes':len(raw),'terms':len(terms),'templates':len(done),'generic_templates_unchanged':95,'rebuilt_templates':len(new),'rebuilt_rows':sum(len(s['proof'])for s in new),'root':root,'root_rows':len(sc['proof']),'root_guards':guards,'tree_nodes':sizes[root],'tree_depth':depths[root],'seconds':time.monotonic()-START,'scope':'Actual supplied composition witness at requested C1 coordinates, from the exact permuted old EmptyClass(X17) AND Fun(f23,X17,Y19) premise. Full hygienic P/U/graph normalization and canonical input conversion remain separate.'}
out=H/'native-c1-whole-witness-coordinate-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items()if k!='root_guards'},indent=2))
