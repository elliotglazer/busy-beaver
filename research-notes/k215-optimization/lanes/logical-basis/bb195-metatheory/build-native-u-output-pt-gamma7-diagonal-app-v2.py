"""Rebuild and replay the exact symbolic-row App leaves for C1 Gamma7."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import hashlib,json,copy,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';setup=H/'setup-native-u-output-pt-gamma7.py';assert hashlib.sha256(setup.read_bytes()).hexdigest()=='e83194ef43507d27b9b6fdb06cd681fac6512b06dff659e6b99f15c3c7f8dc7c';e={'__file__':str(setup)};exec(compile(setup.read_text(),str(setup),'exec'),e);g=e['g'];START=time.monotonic()
SP='bc99caf62ab30c9f0c0f45ed7eed14cc7600c3c1019342adf88f3d261cc7cb6d';raw=(H/'native-u-ps-gamma8-app-certificate.json').read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==SP;src=json.loads(raw);base=g['prefix'];assert src['templates'][:97]==base['templates']
terms=copy.deepcopy(base['terms']);ix={tuple(z):j for j,z in enumerate(terms)}
def term(k,*a):
 z=(k,*a)
 if z not in ix:assert len(terms)<50000;ix[z]=len(terms);terms.append(list(z))
 return ix[z]
perm={34:35}
@lru_cache(None)
def tr(j):
 z=src['terms'][j]
 if z[0]=='NUM':return term('NUM',perm.get(z[1],z[1]))
 if z[0]=='VAR':return term('VAR','outputPTGamma7App',z[2])
 return term(z[0],tr(z[1]),tr(z[2]))
added=[]
for old,new in [('uPSGamma8AppOldToActual','outputPTGamma7DiagonalOldToActual'),('uPSGamma8AppActualToOld','outputPTGamma7DiagonalActualToOld')]:
 s=copy.deepcopy(next(s for s in src['templates']if s['name']==old));s['name']=new;s['parameters']=[tr(j)for j in s['parameters']];s['output']=tr(s['output'])
 for key in('guards','disequalities'):s[key]=[[tr(a),tr(b)]for a,b in s[key]]
 for r in s['proof']:
  r['formula']=tr(r['formula']);a=r['args'];rule=r['rule']
  if rule=='CALL':r['args']=[a[0],[tr(j)for j in a[1]],a[2]]
  elif rule=='MP':pass
  elif rule=='GEN':r['args']=[tr(a[0]),a[1]]
  elif rule=='R8':r['args']=[*[tr(j)for j in a[:4]],a[4]]
  else:r['args']=[tr(j)for j in a]
 added.append(s)
@lru_cache(None)
def enc(a):
 if a[0]=='F':return term('NUM',1)
 if a[0]=='R':return term('R',term('NUM',a[1]),term('NUM',a[2]))
 if a[0]=='I':return term('I',enc(a[1]),enc(a[2]))
 return term('Q',term('NUM',a[1]),enc(a[2]))
row=added[0]['parameters'][0]
@lru_cache(None)
def inst(j,n):
 if j==row:return term('NUM',n)
 z=terms[j]
 if z[0]in('NUM','VAR'):return j
 return term(z[0],inst(z[1],n),inst(z[2],n))
instances={}
for n,key in[(30,'ParameterApp')]:
 a=e['pm'][key];b=e['pb'][key];ai,bi=enc(a),enc(b)
 assert inst(added[0]['output'],n)==term('I',ai,bi)and inst(added[1]['output'],n)==term('I',bi,ai);instances[str(n)]={'old':ai,'actual':bi}
for s in added:
 gs=[]
 for a,b in s['disequalities']:
  if row in(a,b):gs.append(terms[b if a==row else a][1])
  else:assert terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]
 assert sorted(gs)==[5,36]
cert={**base,'format':'native-c1-gamma7-diagonal-symbolic-app-v1','terms':terms,'templates':base['templates']+added,'roots':[s['name']for s in added],'parent_certificate_sha256':g['INPUTS']['parent'][1],'source_certificate_sha256':SP,'reconstruction_map':perm,'instances':instances,'source_clause_pair':[7015,12862],'meaning':'Two fully rebuilt native App directions at members35/35, fixed old layout and canonical Pair36/37/38/39, probe4096. Only row is a guarded schema parameter. No general label-substitution rule.'}
r=W/'lanes/k-schema/viable-alternative/review_native_empty_relation_steps.py';v={'__file__':str(r)};exec(compile(r.read_text().split('SUBPIN=')[0],str(r),'exec'),v);replay=v['ns']['replay'];done,_,_,_=replay(cert);negative=[]
for idx in(97,98):
 for forbidden in(5,36):
  c=copy.deepcopy(cert);s=c['templates'][idx];k=next(k for k,(a,b)in enumerate(s['disequalities'])if row in(a,b)and c['terms'][b if a==row else a]==['NUM',forbidden]);del s['disequalities'][k]
  try:replay(c)
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(str(idx)+' missing row guard '+str(forbidden))
  else:raise AssertionError('accepted guard')
 for rule in('HYP','SUBST'):
  c=copy.deepcopy(cert);c['templates'][idx]['proof'][0]['rule']=rule
  try:replay(c)
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(str(idx)+' '+rule)
  else:raise AssertionError('accepted new rule')
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-START<25;p=H/'native-u-output-pt-gamma7-diagonal-app-certificate.json';assert not p.exists();p.write_bytes(raw)
report={'status':'OUTPUT_PT_GAMMA7_APP_RECONSTRUCTION_NATIVE_PASS_PENDING_REVIEW','utc':datetime.now(timezone.utc).isoformat(),'certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'rows':[len(s['proof'])for s in added],'guards':[len(s['disequalities'])for s in added],'terms':len(terms),'negative_controls':negative,'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()};p=H/'native-u-output-pt-gamma7-diagonal-app-generation.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
