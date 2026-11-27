"""Independent exact-source and native proof review of shallow Gamma10."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,json,hashlib,time
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization')
HERE=ROOT/'review'
META=ROOT/'lanes/logical-basis/bb195-metatheory'
seed=META/'check-gamma0-shared-app-independent.py'
assert hashlib.sha256(seed.read_bytes()).hexdigest()=='1f7f211d29bdc9971e1f078cfb54e0f85a45f2db488cda7c979299d642bc8b38'
env={'__file__':str(seed)}
body=[]
for st in ast.parse(seed.read_text(encoding='utf-8-sig')).body:
 if isinstance(st,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='a' for t in st.targets):break
 body.append(st)
exec(compile(ast.Module(body=body,type_ignores=[]),str(seed),'exec'),env)
# Reuse independently checked compact syntax functions, not producer code.
for key in ('load','canon','mk','imp','conj','allguard','exists','db','fv','ct','num','i','q','neg','And','F','E','K','P','SP','OP','PP','S','O','sm','om','op0','np0'):globals()[key]=env[key]
START=time.monotonic()
LP='b98b8e3eb54724e583508863fcb0db0ebc84339718eb3b5d1e8e5243f7fec6e1'
L=load(E/'native-c2-gamma10-linked-certificate.json',LP)
spec={
'outer':(E/'native-c2-gamma10-outer-alpha-certificate.json','c16f3c4f5be3bab941989600440ef2c378527b178e2e2f4aad18ac77fdc9059e'),
'filter':(E/'native-c2-gamma10-filter-member-alpha-certificate.json','9a9ca97c452f7a07b5ddffcfa477e136c321e22d9f672dd9594fe5a0b213bad5'),
'well_param':(E/'native-c2-shared-well26support27-v2-certificate.json','1bc77186dd6c655491d1b33eb90f9d4b963809fbbcfef419d21a8a2117f60597'),
'well_output':(E/'native-c2-gamma2-output-well-certificate.json','6791463a9b0e6bf4d8bfa9c9b595ef95931ba7808e4ce8c978c443aea1fee6c7'),
'well_second':(E/'native-c2-gamma2-second-param-well-certificate.json','f1464ef3192da8aac6bbfed69eb4f48566f28176e731b49c89a1e76f58d84a55'),
'apps':(E/'native-c2-gamma2-shared-app-certificate.json','ebced80f458d0287c27727dde9c4b501e0ed9250d12f6c5794c30a694810660f'),
'edge':(E/'native-c2-gamma9-inner-edge-app-certificate.json','27cb7337c33983697165377ac92a3602424026d790afe3136ec281237d138ea5'),
'domains':(ROOT/'lanes/q-machine/viable-alternative/native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),
'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
certs={k:load(*v)for k,v in spec.items()}
maps={k:canon(c['terms'])for k,c in certs.items()};lm=canon(L['terms'])
# Borrow syntax-only helpers from the independent Gamma9 auditor.
helper=META/'check-gamma9-complete-linked-independent.py'
assert hashlib.sha256(helper.read_bytes()).hexdigest()=='fc920d0e5fb39c5bd2d5c3f16489ca95813e8db43d27dc03e07211d739382198'
captures=[]
for st in ast.parse(helper.read_text()).body:
 if isinstance(st,ast.FunctionDef)and st.name in {'parts8','labs','safe','renamed','rowform','putter'}:
  exec(compile(ast.Module(body=[st],type_ignores=[]),str(helper),'exec'),globals())
def clauses(j):
 out=[]
 for _ in range(10):a,j=conj(j);out.append(a)
 return out+[j]
oldg=clauses(op0)[10];newg=clauses(np0)[10]
assert oldg==om[7355]and newg==sm[11454]
common=safe(op0,17,24);old=clauses(common)[10]
assert old==safe(oldg,17,24)and ct[old][:2]==('Q',num(101))
assert captures.count((17,24,24,101))==1 and fv(old)==fv(newg)=={1,24}
assert safe(common,20,25)==common
oparts=parts8(oldg,[24,25,26,27,22,23,6,7,30])
nparts=parts8(newg,[26,27,28,29,30,31,32,33,34])
assert oparts['Filter']==om[7330] and oparts['DiagA']==om[7298]and oparts['EdgeB']==om[7306]
assert nparts['Filter']==sm[11429]and nparts['DiagA']==sm[11406]and nparts['EdgeB']==sm[11349]
assert fv(oparts['DiagA'])=={1,6,24,30}and fv(oparts['EdgeB'])=={1,6,26,30}
assert fv(nparts['DiagA'])=={1,26,32,34}and fv(nparts['EdgeB'])=={1,28,32,34}
# Pay the actual wrapper positions; numeric global remapping would capture.
moves=[]
def moveall(j,y,k):
 t=ct[j];assert t[0]=='Q'
 x=ct[t[1]][1];moves.append((x,y));a,b=imp(safe(t[2],x,y))
 return q(y,i(a,k(b)))
def moveex(j,y,k):
 a,b=imp(j);assert b==F and ct[a][0]=='Q'
 x=ct[ct[a][1]][1];moves.append((x,y))
 payload,b=imp(ct[a][2]);assert b==F
 d,tail=conj(safe(payload,x,y))
 return neg(q(y,neg(And(d,k(tail)))))
def underimp(j,k):
 a,b=imp(j);return i(a,k(b))
middle=moveall(old,26,lambda b:moveall(b,27,lambda c:underimp(c,lambda d:moveall(d,28,lambda e:moveall(e,29,lambda f:underimp(f,lambda g:moveex(g,30,lambda h:moveex(h,31,lambda z:z))))))))
assert moves==[(101,26),(25,27),(102,28),(27,29),(22,30),(23,31)]
assert db(middle)==db(old)==db(newg) and fv(middle)=={1,24}
midparts=parts8(middle,[26,27,28,29,30,31,6,7,30]);oldfilter=midparts['Filter']
partial,mc=renamed(oldfilter,{6:32,7:33,30:34})
assert mc==Counter({6:1,7:1,30:1})and db(oldfilter)==db(partial)
assert fv(partial)==fv(oldfilter)=={1,24,26,28,30}
assert 30 not in fv(midparts['Inner'])and 30 in fv(midparts['AppT'])
defs={'OldAlignedGamma10':old,'OuterRenamedGamma10':middle,'ActualGamma10':newg,'OldAlignedFilter':oldfilter,'MembersRenamedGamma10Filter':partial,'ActualFilter':nparts['Filter']}
assert {k:lm[v]for k,v in L['definitions'].items()}==defs
for alias,ds,a,b,nr,nd in [
 ('outer',{'OldAlignedP0Gamma10':old,'OuterRenamedGamma10':middle},old,middle,15538,172),
 ('filter',{'OldAlignedGamma10Filter':oldfilter,'MembersRenamedGamma10Filter':partial},oldfilter,partial,7280,69)]:
 c=certs[alias];m=maps[alias];sc=c['templates'][-1]
 assert c['terms'][:len(P['terms'])]==P['terms']and c['templates'][:97]==P['templates']and c['parent_certificate_sha256']==PP
 assert {k:m[v]for k,v in c['definitions'].items()}==ds
 assert not sc['parameters']and not sc['guards']and m[sc['output']]==i(a,b)
 assert len(sc['proof'])==nr and len(sc['disequalities'])==nd
 for a,b in sc['disequalities']:assert c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]
# Both inner Apps are x,z. Validate exact reused symbolic interfaces at rows26/28.
c=certs['edge'];m=maps['edge'];rp=c['definitions']['row_parameter'];rv=m[rp]
for key,oldrow,newrow in [('DiagA',24,26),('EdgeB',26,28)]:
 a=oparts[key]
 for x,y in [(oldrow,newrow),(6,32),(30,34)]:a=safe(a,x,y)
 b=nparts[key];aa,ca=rowform(a,newrow,rv);bb,cb=rowform(b,newrow,rv)
 assert ca=={5}and cb=={35}and db(a)==db(b)
 for sc,l,r in zip(c['templates'][97:],[aa,bb],[bb,aa]):
  assert sc['parameters']==[rp]and not sc['guards']and m[sc['output']]==i(l,r)
  vg=[]
  for x,y in sc['disequalities']:
   if rp in(x,y):vg.append(c['terms'][y if x==rp else x][1])
  assert sorted(vg)==[5,35]
for alias,key,name,direction in [('well_param','WellA','actual9850ToOldWell26Support27',-1),('well_second','WellB','actual10037ToOldWell28Support29',-1),('well_output','WellT','oldWell30Support31ToActual10861',1)]:
 c=certs[alias];m=maps[alias];sc=next(s for s in c['templates']if s['name']==name);a,b=midparts[key],nparts[key]
 assert m[sc['output']]==(i(a,b)if direction==1 else i(b,a))
reader=META/'check-native-library-q218.py'
RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
ns={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),ns)
replay=ns['ns']['replay'];verified={}
for k,c in certs.items():
 assert time.monotonic()-START<25
 assert not any(r['rule']=='CODE_ALIAS_R00'for s in c['templates']for r in s['proof'])
 verified[k],_,_,_=replay(c)
extra={'composition','distribution','neighborhoodProbe100To4096','neighborhoodProbe4096To100'}
def native(alias,name,args):
 c=certs[alias];assert name in set(c['roots'])|(extra if alias=='ops'else set())
 s=verified[alias][name];assert len(args)==len(s['parameters'])and not s['guards'];sub=dict(zip(s['parameters'],args))
 @lru_cache(None)
 def val(j):
  if j in sub:return sub[j]
  t=c['terms'][j]
  if t[0]=='NUM':return mk(*t)
  assert t[0]in('I','Q','R','E');return mk(t[0],val(t[1]),val(t[2]))
 for x,y in s['disequalities']:
  u,v=ct[val(x)],ct[val(y)];assert u[0]==v[0]=='NUM'and u[1]!=v[1]
 return val(s['output'])
def check(packet):
 assert packet['parent_pins']=={k:v[1]for k,v in spec.items()}
 assert packet['full_x0_sha256']==SP and packet['whole_witness_sha256']==OP
 assert(packet['old_gamma10_source_term'],packet['actual_gamma10_source_term'])==(7355,11454)
 pm=canon(packet['terms']);assert {k:pm[v]for k,v in packet['definitions'].items()}==defs
 out=[]
 for j,r in enumerate(packet['proof']):
  rule=r['rule'];a=r['args']
  if rule=='CALL':f=native(r['parent'],r['export'],[pm[x]for x in a])
  elif rule=='MP':
   assert len(a)==2 and all(type(k)is int and 0<=k<j for k in a)
   p,f=imp(out[a[0]]);assert p==out[a[1]]
  else:
   assert rule=='GEN'and len(a)==2;z,k=a
   assert type(k)is int and 0<=k<j and ct[pm[z]][0]=='NUM';f=mk('Q',pm[z],out[k])
  assert f==pm[r['formula']];out.append(f)
 assert packet['endpoint']==len(out)-1 and out[-1]==pm[packet['output']]==i(old,newg)
 return out
rows=check(L);assert len(rows)==224
calls=Counter((r['parent'],r['export'],tuple(L['terms'][x][1]for x in r['args']))for r in L['proof']if r['rule']=='CALL'and r['parent']in('apps','edge'))
assert calls==Counter({('apps',name,(v,)):1 for name in certs['apps']['roots']for v in(24,30)}|{('edge',name,(v,)):1 for name in certs['edge']['roots']for v in(26,28)})
negative=[]
def reject(c,label,fn):
 assert time.monotonic()-START<25
 try:fn(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for alias in ('outer','filter'):
 for mode in ('guard','selfMP','GEN_forward','reverse'):
  c=copy.deepcopy(certs[alias]);s=c['templates'][-1];term,put,ix=putter(c['terms'])
  if mode=='guard':del s['disequalities'][len(s['disequalities'])//2]
  elif mode=='selfMP':j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
  elif mode=='GEN_forward':next(r for r in s['proof']if r['rule']=='GEN')['args'][1]=len(s['proof'])
  else:a,b=imp(maps[alias][s['output']]);s['output']=put(i(b,a));s['proof'][s['endpoint']]['formula']=s['output']
  reject(c,alias+'_'+mode,replay)
for mode in ('wrong_parent','invented_rule','wrong_clause','reverse_output','drop_input','self_MP','GEN_forward','edge_row5','edge_row35','wrong_final_dependency'):
 c=copy.deepcopy(L);term,put,ix=putter(c['terms'])
 if mode=='wrong_parent':c['parent_pins']['filter']='0'*64
 elif mode=='invented_rule':c['proof'][0]['rule']='SUBST'
 elif mode=='wrong_clause':c['actual_gamma10_source_term']=11398
 elif mode=='reverse_output':c['output']=put(i(newg,old))
 elif mode=='drop_input':c['output']=put(newg)
 elif mode=='self_MP':j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 elif mode=='GEN_forward':next(r for r in c['proof']if r['rule']=='GEN')['args'][1]=len(c['proof'])
 elif mode.startswith('edge_row'):next(r for r in c['proof']if r['rule']=='CALL'and r['parent']=='edge')['args'][0]=term('NUM',int(mode[8:]))
 else:c['proof'][-1]['args'][1]=0
 reject(c,'link_'+mode,check)
assert old!=om[7355]and ct[old][1]==num(101)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'PASS_EXACT_SHALLOW_GAMMA10_NATIVE','certificate_sha256':LP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'reader_sha256':RP,'source_sha256':SP,'whole_witness_sha256':OP,'parent_pins':L['parent_pins'],'replayed_templates':{k:len(v)for k,v in verified.items()},'source_clause_positions':[7355,11454],'common_P0_source':[7385,11484],'outer_moves':moves,'linked_rows':len(rows),'negative_controls':negative,'seconds':time.monotonic()-START,'kernel_complete':False}
assert report['seconds']<25
out=HERE/'q-gamma10-independent-check.json';assert not out.exists()
out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
