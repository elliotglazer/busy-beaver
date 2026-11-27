"""Exact source reconstruction, C3 interface and bounded negative controls."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import copy,json,hashlib,time
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';START=time.monotonic()
CP='cbfbe4a088cc0a1b9f44805953fd80bfd9ab24bf8321e9ebe2c645d6b5682e44';OP='f5b2bb840d39ae21fc4f3e67848bf4c143dc8c582f17c71d754aadf7493d0e0e';PP='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36';SIDE='465acb6ae4b570ce53bf57b5442f5efda1c98e1126e860213cfddc030604928b';SP='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(H/'native-c3-whole-witness-coordinate-certificate.json',CP);O=load(W/'review/q218-u-integration/native-empty-source-typed-u-inverse-certificate.json',OP);P=load(M/'native-r-only-library-q218.json',PP);SIDEOBJ=load(H/'c3-whole-witness-coordinate-source-intake.json',SIDE);X=load(H/'x0-full-definition-block-v1.json',SP)
reader=H/'review_native_empty_relation_steps.py';assert hashlib.sha256(reader.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1';env={'__file__':str(reader)};exec(compile(reader.read_text().split('SUBPIN=')[0],str(reader),'exec'),env);replay=env['ns']['replay']
pairs=[(11,17),(12,19),(31,21),(3,23),(14,24)];sigma={a:b for pair in pairs for a,b in(pair,pair[::-1])};generic={s['name']:s for s in P['templates']}
def check(c):
 assert time.monotonic()-START<25
 assert c['parent_certificate_sha256']==PP and c['source_witness_sha256']==OP and c['source_intake_sha256']==SIDE and c['coordinate_transpositions']==[list(p)for p in pairs]
 assert c['templates'][:95]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']and len(c['templates'])==148 and len(c['terms'])==43823
 ts=c['terms'];pool={tuple(t):j for j,t in enumerate(ts)};assert len(pool)==len(ts)
 @lru_cache(None)
 def tr(j):
  t=O['terms'][j]
  if t[0]=='NUM':return pool['NUM',sigma.get(t[1],t[1])]
  if t[0]=='VAR':return pool[tuple(t)]
  return pool[t[0],tr(t[1]),tr(t[2])]
 assert all(tr(j)==j for j in range(len(P['terms'])))
 names={s['name']:(s['name']if s['name']in generic else'c3_'+s['name'])for s in O['templates']};named={a:b for a,b in names.items()if a!=b}
 assert c['descendant_name_prefix']=='c3_'and SIDEOBJ['descendant_name_map']==named and SIDEOBJ['template_indices_unchanged']==list(range(148))
 concrete=[s for s in O['templates']if s['name']not in generic];assert len(concrete)==53
 for old,new in zip(concrete,c['templates'][95:]):
  assert new['name']==names[old['name']]and new['parameters']==[tr(j)for j in old['parameters']]
  for k in('guards','disequalities'):assert new[k]==[[tr(j)for j in a]for a in old[k]]
  assert new['output']==tr(old['output'])and new['endpoint']==old['endpoint']and len(new['proof'])==len(old['proof'])
  for r,s in zip(old['proof'],new['proof']):
   assert s['rule']==r['rule']and s['formula']==tr(r['formula']);kind=r['rule'];a=r['args']
   if kind=='CALL':want=[names[a[0]],[tr(j)for j in a[1]],a[2]]
   elif kind=='GEN':want=[tr(a[0]),a[1]]
   elif kind in('MP','CODE_ALIAS_R00'):want=a
   elif kind=='R8':want=[*[tr(j)for j in a[:4]],a[4]]
   else:want=[tr(j)for j in a]
   assert s['args']==want
 assert c['definitions']=={k:tr(j)for k,j in O['definitions'].items()}
 logical=hashlib.sha256(json.dumps({k:c[k]for k in('terms','templates','roots','definitions')},separators=(',',':')).encode()).hexdigest();assert logical==SIDEOBJ['logical_content_sha256']
 root=names[O['roots'][0]];assert c['roots']==[root]and c['templates'][-1]['name']==root
 @lru_cache(None)
 def fv(j):
  t=ts[j]
  if t[0]=='NUM':assert t[1]==1;return frozenset()
  if t[0]=='R':return frozenset(ts[x][1]for x in t[1:])
  if t[0]=='I':return fv(t[1])|fv(t[2])
  assert t[0]=='Q';return fv(t[2])-{ts[t[1]][1]}
 def setup(t):
  f=next(i for i,z in enumerate(t)if z==['NUM',1])
  def im(j):assert t[j][0]=='I';return t[j][1:]
  def ad(j,z):assert t[j][0]=='Q'and t[t[j][1]]==['NUM',z];return im(t[j][2])
  def both(j):a,ff=im(j);assert ff==f;x,n=im(a);y,ff=im(n);assert ff==f;return x,y
  def ex(j,z):q,ff=im(j);assert ff==f and t[q][0]=='Q'and t[t[q][1]]==['NUM',z];b,ff=im(t[q][2]);assert ff==f;return b
  return im,ad,both,ex
 im,ad,both,ex=setup(ts);sc=c['templates'][-1];premise,out=im(sc['output']);ec,bij=both(premise);drow,j=both(ex(out,23));body=ex(j,24);typed,graphs=both(body);dsupport,j=both(typed);well,j=both(j);po,j=both(j);uo,j=both(j);cl,j=both(j);empty,na=both(j);reverse,graph=both(graphs)
 assert premise==c['definitions']['SourcePremise']and ec==c['definitions']['EmptyClass_X11']and bij==c['definitions']['Bij_f31_X11_Y12']
 assert out!=c['definitions']['Inverse_row_body']and body==c['definitions']['Inverse_support_body']and typed==c['definitions']['PUEmptyClass_support_body']
 for key,j in [('P_row3',po),('U_row3',uo),('Class_row3',cl),('EmptyClass_row3',empty),('NoApp_empty3',na),('Bij_h3_Y12_X11',reverse),('Inverse_h3_f31',graph)]:assert j==c['definitions'][key]
 assert fv(sc['output'])==fv(premise)=={1,17,19,21}and fv(reverse)=={1,17,19,23}and fv(graph)=={1,21,23}and fv(po)==fv(uo)=={1,23}
 xi,xa,xb,xe=setup(X['terms']);j=X['roots']['X0Inverse_X17'];scope={}
 for name,z,n in [('Y',19,4),('f',21,3)]:
  scope[name+'Drow'],j=xa(j,z);scope[name+'Dsupport'],j=xa(j,z+1)
  for field in(['Well','P','U','Class']if n==4 else['Well','P','U']):scope[name+field],j=xi(j)
 canonical_bij,goal=xi(j);cdrow,j=xb(xe(goal,23));cdsupport,j=xb(xe(j,24));cw,j=xb(j);cp,j=xb(j);cu,j=xb(j);cb,cg=xb(j)
 actual={'inputBij':canonical_bij,'output':goal,'Drow':cdrow,'Dsupport':cdsupport,'Well':cw,'P':cp,'U':cu,'reverseBij':cb,'inverseGraph':cg}
 assert actual=={'inputBij':13761,'output':14002,'Drow':29,'Dsupport':34,'Well':851,'P':5042,'U':7112,'reverseBij':13969,'inverseGraph':13978}
 assert not sc['parameters']and not sc['guards']and len(sc['disequalities'])==253
 for a,b in sc['disequalities']:assert ts[a][0]==ts[b][0]=='NUM'and ts[a][1]!=ts[b][1]
 done,sizes,depths,counts=replay(c)
 return {'templates':len(done),'rebuilt_source_rows':sum(len(s['proof'])for s in concrete),'free_labels':sorted(fv(sc['output'])),'actual_old_fields':{'premise':premise,'emptyClass':ec,'inputBij':bij,'output':out,'Drow':drow,'Dsupport':dsupport,'Well':well,'P':po,'U':uo,'reverseBij':reverse,'inverseGraph':graph},'canonical_C3_scope':scope,'canonical_C3_fields':actual,'logical_content_sha256':logical,'root_tree_nodes':sizes[root]}
result=check(C);neg=[]
def reject(label,c,fn=check):
 try:fn(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append(label)
 else:raise AssertionError(('accepted corruption',label))
for mode in('bad_map','bad_sidecar','false1','wrong_existential','wrong_Bij_orientation','drop_P','drop_U','stale_CALL','lost_CALL_metadata','wrong_GEN','bad_alias','HYP','self_MP'):
 d=copy.deepcopy(C);ts=d['terms'];pool={tuple(t):i for i,t in enumerate(ts)};r=d['templates'][-1]
 if mode=='bad_map':d['coordinate_transpositions'][0]=[11,18]
 elif mode=='bad_sidecar':d['source_intake_sha256']='0'*64
 elif mode=='false1':ts[pool['NUM',1]]=['NUM',2]
 elif mode=='wrong_existential':r['output']=d['definitions']['Inverse_row_body']
 elif mode=='wrong_Bij_orientation':d['definitions']['Bij_h3_Y12_X11']=d['definitions']['Bij_f31_X11_Y12']
 elif mode=='drop_P':d['definitions']['P_row3']=d['definitions']['Class_row3']
 elif mode=='drop_U':d['definitions']['U_row3']=d['definitions']['Class_row3']
 elif mode=='stale_CALL':
  a=next(a for s in d['templates'][95:]for a in s['proof']if a['rule']=='CALL'and a['args'][0].startswith('c3_'));a['args'][0]=a['args'][0][3:]
 elif mode=='lost_CALL_metadata':next(a for a in r['proof']if a['rule']=='CALL')['args'].pop()
 elif mode=='wrong_GEN':next(a for a in r['proof']if a['rule']=='GEN')['args'][0]=pool['NUM',17]
 elif mode=='bad_alias':next(a for s in d['templates'][95:]for a in s['proof']if a['rule']=='CODE_ALIAS_R00')['formula']=pool['NUM',0]
 elif mode=='HYP':r['proof'][0]['rule']='HYP'
 else:j,a=next((j,a)for j,a in enumerate(r['proof'])if a['rule']=='MP');a['args'][0]=j
 reject(mode,d)
for j in(0,50,100,150,200,252):
 d=copy.deepcopy(C);del d['templates'][-1]['disequalities'][j];reject('missing_guard_'+str(j),d,replay)
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C3_WHOLE_COORDINATE_SOURCE_AND_NATIVE_CHECK_PASS_PENDING_DISTINCT_REVIEW','certificate_sha256':CP,'source_witness_sha256':OP,'source_definition_sha256':SP,'sidecar_sha256':SIDE,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'result':result,'negative_controls':neg,'seconds':time.monotonic()-START,'scope':'Actual transported old inverse witness under exact old antecedent. No assertion of canonical antecedent or P/U/Bij/inverse conversion, full C3, X0 or kernel result.'}
with(H/'native-c3-whole-witness-coordinate-check.json').open('x')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
