"""Join the paid canonical premise conversion to the reviewed actual witness."""
from pathlib import Path
from datetime import datetime,timezone
import json,hashlib,copy,time
H=Path(__file__).resolve().parent;START=time.monotonic()
WP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'
BP='18dfa1772d64443596b5ef79668bfb057b3b9c185940ea03d6d1f9371d1271c5'
def load(name,pin):
 raw=(H/name).read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
w=load('native-c2-whole-witness-coordinate-certificate.json',WP)
b=load('native-c2-canonical-empty-antecedent-certificate.json',BP)
terms=copy.deepcopy(w['terms']);pool={tuple(t):i for i,t in enumerate(terms)}
def intern(t):
 k=tuple(t)
 if k not in pool:
  assert len(terms)<60000;pool[k]=len(terms);terms.append(list(t))
 return pool[k]
mp=[]
for j,t in enumerate(b['terms']):
 assert time.monotonic()-START<25
 if t[0] in ('NUM','VAR'):z=intern(t)
 else:assert t[1]<j and t[2]<j;z=intern([t[0],mp[t[1]],mp[t[2]]])
 mp.append(z)
ss=copy.deepcopy(w['templates']);by={s['name']:s for s in ss};appended=[]
for s in b['templates']:
 out=copy.deepcopy(s)
 for key in ('parameters',):out[key]=[mp[i] for i in s[key]]
 for key in ('guards','disequalities'):out[key]=[[mp[i] for i in pair] for pair in s[key]]
 out['output']=mp[s['output']]
 for r,old in zip(out['proof'],s['proof']):
  k=old['rule'];a=old['args'];r['formula']=mp[old['formula']]
  if k in ('MP','CODE_ALIAS_R00'):r['args']=copy.deepcopy(a)
  elif k=='GEN':r['args']=[mp[a[0]],a[1]]
  elif k=='CALL':r['args']=[a[0],[mp[i] for i in a[1]],copy.deepcopy(a[2])]
  elif k=='R8':r['args']=[*[mp[i] for i in a[:4]],copy.deepcopy(a[4])]
  else:assert k in ('H1','H2','H3','H4','H5','H6','SYM','GATE_Q218');r['args']=[mp[i] for i in a]
 if out['name'] in by:assert out==by[out['name']]
 else:ss.append(out);by[out['name']]=out;appended.append(out['name'])
assert len(appended)==3
bridge=by[b['roots'][0]];witness=by[w['roots'][0]]
def imp(i):
 t=terms[i];assert t[0]=='I';return t[1],t[2]
A,B=imp(bridge['output']);BB,C=imp(witness['output']);assert B==BB
I=lambda a,b:intern(['I',a,b])
AC=I(A,C);major=I(bridge['output'],I(witness['output'],AC))
comp=by['composition'];assert len(comp['parameters'])==3
cache={};env=dict(zip(comp['parameters'],(A,B,C)))
def inst(i):
 if i in env:return env[i]
 if i in cache:return cache[i]
 t=terms[i];v=intern(t) if t[0] in ('NUM','VAR') else intern([t[0],inst(t[1]),inst(t[2])]);cache[i]=v;return v
assert inst(comp['output'])==major
proof=[{'rule':'CALL','args':[bridge['name'],[],[]],'formula':bridge['output']},
 {'rule':'CALL','args':[witness['name'],[],[]],'formula':witness['output']},
 {'rule':'CALL','args':['composition',[A,B,C],[]],'formula':major},
 {'rule':'MP','args':[2,0],'formula':I(witness['output'],AC)},
 {'rule':'MP','args':[3,1],'formula':AC}]
guards=sorted({tuple(sorted(pair)) for sc in (bridge,witness) for pair in sc['disequalities']})
for a,c in guards:assert terms[a][0]==terms[c][0]=='NUM' and terms[a][1]!=terms[c][1]
root={'name':'canonicalEmptyClass17SuppliesActualConstantWitness22_23','parameters':[],'guards':[],'disequalities':[list(pair) for pair in guards],'output':AC,'proof':proof,'endpoint':4};ss.append(root)
cert={**w,'format':'native-c2-canonical-empty-supplied-witness-v1','terms':terms,'templates':ss,'roots':[root['name']],'source_witness_sha256':WP,'antecedent_bridge_sha256':BP,'definitions':{**w['definitions'],'CanonicalEmptyClass17':A,'SuppliedWitnessAntecedent17':B,'ActualConstantWitness22_23':C},'meaning':'The actual reviewed Ex22/Ex23 constant witness is now supplied from the literal canonical full-X0 EmptyClass17 premise by paid native binder/probe conversion and two MP steps. Existing output properties remain old permuted definitions; P/U and full hygienic C2 are not claimed.'}
reader=H/'review_native_empty_relation_steps.py';env2={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env2)
done,sizes,depths,counts=env2['ns']['replay'](cert)
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3145728,('artifact cap',len(raw));assert time.monotonic()-START<25
out=H/'native-c2-canonical-empty-supplied-witness-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'ACTUAL_WITNESS_CONSUMPTION_REPLAY_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'templates':len(ss),'source_templates_preserved':len(w['templates']),'added_bridge_templates':appended,'root':root['name'],'root_rows':len(proof),'root_guards':len(guards),'tree_nodes':sizes[root['name']],'tree_depth':depths[root['name']],'seconds':time.monotonic()-START,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
out=H/'native-c2-canonical-empty-supplied-witness-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
