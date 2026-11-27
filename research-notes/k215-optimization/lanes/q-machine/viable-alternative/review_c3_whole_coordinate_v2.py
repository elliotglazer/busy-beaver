"""Independent full finite C3 inverse-witness coordinate reconstruction audit."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import copy,json,hashlib,time
OWN=Path(__file__).resolve().parent;W=OWN.parents[2];K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';START=time.monotonic()
CP='cbfbe4a088cc0a1b9f44805953fd80bfd9ab24bf8321e9ebe2c645d6b5682e44';OP='f5b2bb840d39ae21fc4f3e67848bf4c143dc8c582f17c71d754aadf7493d0e0e';PP='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36';SP='465acb6ae4b570ce53bf57b5442f5efda1c98e1126e860213cfddc030604928b';XP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
def load(path,pin):
 b=path.read_bytes();assert len(b)<=3*1048576 and hashlib.sha256(b).hexdigest()==pin;return json.loads(b)
C=load(K/'native-c3-whole-witness-coordinate-certificate.json',CP);O=load(W/'review/q218-u-integration/native-empty-source-typed-u-inverse-certificate.json',OP);P=load(M/'native-r-only-library-q218.json',PP);SID=load(K/'c3-whole-witness-coordinate-source-intake.json',SP);X=load(K/'x0-full-definition-block-v1.json',XP)
pairs=[(11,17),(12,19),(31,21),(3,23),(14,24)];sigma={}
for a,b in pairs:assert a not in sigma and b not in sigma;sigma[a]=b;sigma[b]=a
assert all(sigma[sigma[a]]==a for a in sigma)and 0 not in sigma and 1 not in sigma
generic={s['name']:s for s in P['templates']}
concrete=[s for s in O['templates']if s['name']not in generic]
names={s['name']:(s['name']if s['name']in generic else'c3_'+s['name'])for s in O['templates']}
assert len(names)==130 and len(concrete)==53 and O['terms'][:len(P['terms'])]==P['terms']
assert sum(s['name']in generic for s in O['templates'])==77
assert all(s==generic[s['name']]for s in O['templates']if s['name']in generic)
assert SID['source_witness_sha256']==OP and SID['generic_parent_sha256']==PP and SID['coordinate_transpositions']==[list(x)for x in pairs]
assert SID['descendant_name_map']=={a:b for a,b in names.items()if a!=b}and SID['template_indices_unchanged']==list(range(148))and SID['term_indices_unchanged']is True
# Separate structural pool, used only to extract and compare literal formulas.
ts=[];ix={}
def mk(*t):
 if t not in ix:assert len(ts)<50000;ix[t]=len(ts);ts.append(t)
 return ix[t]
def it(c,j):
 @lru_cache(None)
 def go(k):
  assert type(k)is int and 0<=k<len(c['terms']);t=c['terms'][k]
  if t[0]in('NUM','VAR'):return mk(*t)
  assert t[0]in('I','Q','R','E')and len(t)==3 and all(type(v)is int and 0<=v<k for v in t[1:])
  return mk(t[0],go(t[1]),go(t[2]))
 return go(j)
N=lambda n:mk('NUM',n);F=N(1);I=lambda a,b:mk('I',a,b);Q=lambda n,a:mk('Q',N(n),a)
def im(j):assert ts[j][0]=='I';return ts[j][1:]
def both(j):n,f=im(j);assert f==F;a,nb=im(n);b,f=im(nb);assert f==F;return a,b
def ex(j,n):q,f=im(j);assert f==F and ts[q][:2]==('Q',N(n));a,f=im(ts[q][2]);assert f==F;return a
def ad(j,n):assert ts[j][:2]==('Q',N(n));return im(ts[j][2])
@lru_cache(None)
def fv(j):
 t=ts[j]
 if t[0]=='NUM':assert t[1]==1;return frozenset()
 if t[0]=='R':return frozenset(ts[v][1]for v in t[1:])
 if t[0]=='I':return fv(t[1])|fv(t[2])
 assert t[0]=='Q';return fv(t[2])-{ts[t[1]][1]}
@lru_cache(None)
def lexical_map(j):
 t=ts[j]
 if t[0]=='NUM':return N(sigma.get(t[1],t[1]))
 if t[0]=='VAR':return j
 return mk(t[0],lexical_map(t[1]),lexical_map(t[2]))
def witness_fields(c,h,s):
 prem,out=im(it(c,c['templates'][-1]['output']));ec,bij=both(prem)
 dh,j=both(ex(out,h));supportbody=ex(j,s);typed,graphs=both(supportbody)
 ds,j=both(typed);well,j=both(j);po,j=both(j);uo,j=both(j);cl,j=both(j);empty,noapp=both(j);reverse,inverse=both(graphs)
 return {'premise':prem,'EC':ec,'Bij':bij,'output':out,'supportbody':supportbody,'typed':typed,'Drow':dh,'Dsupport':ds,'Well':well,'P':po,'U':uo,'Class':cl,'EmptyClass':empty,'NoApp':noapp,'reverseBij':reverse,'inverseGraph':inverse}
oldf=witness_fields(O,3,14);newf=witness_fields(C,23,24)
assert {k:lexical_map(v)for k,v in oldf.items()}==newf
assert fv(oldf['premise'])=={1,11,12,31}and fv(newf['premise'])==fv(newf['output'])=={1,17,19,21}
assert fv(newf['P'])==fv(newf['U'])=={1,23}and fv(newf['reverseBij'])=={1,17,19,23}and fv(newf['inverseGraph'])=={1,21,23}
# Decode canonical C3 independently, while preserving its unproved comparison.
c3=it(X,X['roots']['X0Inverse_X17']);j=c3;canonical_guards=[]
for z,n in ((19,4),(21,3)):
 d,j=ad(j,z);ds,j=ad(j,z+1);canonical_guards.extend([d,ds])
 for _ in range(n):g,j=im(j);canonical_guards.append(g)
bij,goal=im(j);d,j=both(ex(goal,23));s,j=both(ex(j,24));well,j=both(j);po,j=both(j);uo,j=both(j);reverse,inverse=both(j)
canonical_fields={'inputBij':bij,'output':goal,'Drow':d,'Dsupport':s,'Well':well,'P':po,'U':uo,'reverseBij':reverse,'inverseGraph':inverse}
canonical_ids={'inputBij':13761,'output':14002,'Drow':29,'Dsupport':34,'Well':851,'P':5042,'U':7112,'reverseBij':13969,'inverseGraph':13978}
assert {k:it(X,v)for k,v in canonical_ids.items()}==canonical_fields and newf['output']!=goal
assert it(C,C['definitions']['SourcePremise'])==newf['premise']
fielddefs={'EC':'EmptyClass_X11','Bij':'Bij_f31_X11_Y12','supportbody':'Inverse_support_body','typed':'PUEmptyClass_support_body','P':'P_row3','U':'U_row3','Class':'Class_row3','EmptyClass':'EmptyClass_row3','NoApp':'NoApp_empty3','reverseBij':'Bij_h3_Y12_X11','inverseGraph':'Inverse_h3_f31'}
for k,name in fielddefs.items():assert it(C,C['definitions'][name])==newf[k]
# Inspect every transformed term reference, guard and CALL metadata position.
def source_check(c):
 assert c['parent_certificate_sha256']==PP and c['source_witness_sha256']==OP and c['source_intake_sha256']==SP
 assert c['coordinate_transpositions']==[list(x)for x in pairs]and c['descendant_name_prefix']=='c3_'
 assert c['templates'][:95]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']
 assert len(c['templates'])==148 and len(c['terms'])==43823<50000
 terms=c['terms'];table={tuple(t):k for k,t in enumerate(terms)};assert len(table)==len(terms)
 @lru_cache(None)
 def tr(k):
  t=O['terms'][k]
  if t[0]=='NUM':return table['NUM',sigma.get(t[1],t[1])]
  if t[0]=='VAR':return table[tuple(t)]
  return table[t[0],tr(t[1]),tr(t[2])]
 assert all(tr(j)==j for j in range(len(P['terms'])))
 rows=0;rules=Counter()
 for old,new in zip(concrete,c['templates'][95:]):
  assert new['name']==names[old['name']]and new['parameters']==[tr(v)for v in old['parameters']]
  assert new['endpoint']==old['endpoint']and new['output']==tr(old['output'])
  for k in('guards','disequalities'):assert new[k]==[[tr(v)for v in pair]for pair in old[k]]
  assert len(new['proof'])==len(old['proof'])
  for a,b in zip(old['proof'],new['proof']):
   rows+=1;rule=a['rule'];rules[rule]+=1;assert set(a)==set(b)and b['rule']==rule and b['formula']==tr(a['formula'])
   args=a['args']
   if rule=='CALL':expected=[names[args[0]],[tr(v)for v in args[1]],args[2]]
   elif rule=='GEN':expected=[tr(args[0]),args[1]]
   elif rule in('MP','CODE_ALIAS_R00'):expected=args
   elif rule=='R8':expected=[*[tr(v)for v in args[:4]],args[4]]
   else:expected=[tr(v)for v in args]
   assert b['args']==expected
 assert rows==33616 and c['definitions']=={k:tr(v)for k,v in O['definitions'].items()}
 assert c['roots']==[names[O['roots'][0]]]==[c['templates'][-1]['name']]
 logical=hashlib.sha256(json.dumps({k:c[k]for k in('terms','templates','roots','definitions')},separators=(',',':')).encode()).hexdigest()
 assert logical==SID['logical_content_sha256']
 return rows,rules,logical
rows,rules,logical=source_check(C)
root=C['templates'][-1];assert not root['parameters']and not root['guards']and len(root['disequalities'])==253
for a,b in root['disequalities']:assert C['terms'][a][0]==C['terms'][b][0]=='NUM'and C['terms'][a][1]!=C['terms'][b][1]
reader=K/'review_native_empty_relation_steps.py';RP='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP
text=reader.read_text();assert text.count('SUBPIN=')==1
ns={'__file__':str(reader)};exec(compile(text.split('SUBPIN=')[0],str(reader),'exec'),ns);replay=ns['ns']['replay']
proved,sizes,depths,counts=replay(C);assert len(proved)==148
assert counts.get('CODE_ALIAS_R00',0)==rules.get('CODE_ALIAS_R00',0)
negative=[]
def reject(name,edit,checker=source_check):
 assert time.monotonic()-START<25;c=copy.deepcopy(C);edit(c)
 try:checker(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('corruption accepted',name))
reject('nonbijective coordinate map',lambda c:c['coordinate_transpositions'].__setitem__(0,[11,19]))
reject('forged sidecar',lambda c:c.__setitem__('source_intake_sha256','0'*64))
reject('altered generic parent',lambda c:c['templates'][0].__setitem__('output',0))
reject('old name in descendant CALL',lambda c:next(r for s in c['templates'][95:]for r in s['proof']if r['rule']=='CALL'and r['args'][0].startswith('c3_'))['args'].__setitem__(0,'nativeS'))
reject('lost CALL witness metadata',lambda c:next(r for r in c['templates'][-1]['proof']if r['rule']=='CALL')['args'].pop())
reject('wrong existential witness',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['Inverse_row_body']))
reject('forward/reverse Bij exchanged',lambda c:c['definitions'].__setitem__('Bij_h3_Y12_X11',c['definitions']['Bij_f31_X11_Y12']))
reject('P field replaced by Class',lambda c:c['definitions'].__setitem__('P_row3',c['definitions']['Class_row3']))
reject('U field replaced by Class',lambda c:c['definitions'].__setitem__('U_row3',c['definitions']['Class_row3']))
reject('primitive label not reconstructed',lambda c:next(r for s in c['templates'][95:]for r in s['proof']if r['rule']=='GEN')['args'].__setitem__(0,0))
for k in(0,126,252):reject('native missing root guard '+str(k),lambda c,k=k:c['templates'][-1]['disequalities'].pop(k),replay)
reject('native open hypothesis',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'),replay)
def self_mp(c):
 j,r=next((j,r)for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='MP');r['args'][0]=j
reject('native forward self MP',self_mp,replay)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_C3_WHOLE_COORDINATE_WITNESS_PASS','certificate_sha256':CP,'sidecar_sha256':SP,'old_inverse_source_sha256':OP,'generic_parent_sha256':PP,'canonical_source_sha256':XP,'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'native_reader_sha256':RP,'coordinate_transpositions':pairs,'templates':len(proved),'unchanged_generic_templates':95,'original_source_templates':130,'original_generic_templates_preserved_by_name':77,'reconstructed_concrete_templates':53,'reconstructed_rows':rows,'reconstructed_rule_counts':dict(rules),'root_literal_guards':253,'root_free_labels':[1,17,19,21],'same_existential_witnesses':[23,24],'canonical_C3_fields_not_claimed':canonical_ids,'logical_content_sha256':logical,'negative_controls':negative,'seconds':time.monotonic()-START,'source_review_conditions':[],'required_corrections':[],'reviewer_draft_correction':'The first reviewer draft incorrectly expected130-template original to have the148-template target layout. It stopped before native replay or any receipt. V2 matches77 unchanged generic schemas by name and compares53 concrete descendants in original order; producer unchanged.','scope':'Exact transported old inverse witness, with literal old EC/Bij premise and old P/U/reverse-Bij/inverse-graph fields. No canonical C3 antecedent/output conversion, fullC3/X0, weak-arithmetic resource or kernel claim.'}
with(OWN/'c3-whole-coordinate-independent-check.json').open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps(report,indent=2))
