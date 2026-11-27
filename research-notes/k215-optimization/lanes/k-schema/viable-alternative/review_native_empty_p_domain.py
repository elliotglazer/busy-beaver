"""Independent compact audit of an actual empty P=sub(P0) witness."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
from collections import Counter
import copy,hashlib,json
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';E=W/'lanes/equality-seed/full-q-n-calculus'
prior=H/'review_native_empty_relation_steps.py'
assert hashlib.sha256(prior.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1'
env={'__file__':str(prior)};exec(compile(prior.read_text().split('SUBPIN=')[0],str(prior),'exec'),env);replay=env['ns']['replay']
def load(p,pin):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
CP='845078a073f85ff0dcaf6224f772a397d081b8fb91cbdcca8911d131ae2c0042'
GP='d1ff17aa1193b15c8664d3b30e64927d89285a3a1c9a26ea2133947641ffa008'
SP='a3338054872fdf2839bb862761379229437eb6135f505c62f0fa848a35637b18'
C=load(M/'native-empty-p-domain-certificate.json',CP);G=load(M/'native-empty-gamma11-p0-certificate.json',GP);S=load(M/'native-empty-supported-subset-certificate.json',SP)
assert hashlib.sha256((E/'native-empty-gamma11-p0-independent-review.txt').read_bytes()).hexdigest()=='a4aac034ee0858d0ffd1c466b7bf270b38ff3394d0ace224f5ea5b6ee482f18f'
assert hashlib.sha256((H/'native-empty-supported-subset-independent-review.txt').read_bytes()).hexdigest()=='90ea061061c454472aa6fadfdf90be1a3f8e133a90effa98c5e7cdc08b61b465'
assert hashlib.sha256((M/'native-empty-p-domain-proof.txt').read_bytes()).hexdigest()=='f6451205938bd6178c155eb04dceddd3cf836bc38037880a3e742f74120ca6be'

def check(c):
 assert c['parent_certificate_sha256']==GP and c['subset_certificate_sha256']==SP
 assert c['templates'][:104]==G['templates'] and c['terms'][:len(G['terms'])]==G['terms']
 assert len(c['templates'])==107 and c['labels']==G['labels'] and c['gamma_parameters']==G['gamma_parameters']
 assert c['retained_input_template_indices']==list(range(107))
 ts=c['terms'];pool={tuple(t):j for j,t in enumerate(ts)};num=lambda n:pool['NUM',n]
 op=lambda k,a,b:pool[k,a,b];i=lambda a,b:op('I',a,b);r=lambda a,b:op('R',a,b);q=lambda a,b:op('Q',a,b)
 neg=lambda a:i(a,num(1));ad=lambda a,b:neg(i(a,neg(b)));iff=lambda a,b:ad(i(a,b),i(b,a));ex=lambda x,a:neg(q(x,neg(a)))
 d,w,row,p,u,v,ps,pt,k,pr,s,sc,support=map(num,(1,2,3,5,6,7,8,9,10,100,11,12,14))
 D=lambda x:q(w,i(r(d,w),r(x,w)));allD=lambda x,a:q(x,i(D(x),a));exD=lambda x,a:ex(x,ad(D(x),a))
 eq=lambda a,b:ad(q(pr,iff(r(a,pr),r(b,pr))),q(pr,iff(r(pr,a),r(pr,b))))
 sing=lambda x,z:allD(k,iff(r(z,k),eq(k,x)))
 dbl=lambda x,y,z:allD(k,iff(r(z,k),i(neg(eq(k,x)),eq(k,y))))
 pair=exD(ps,exD(pt,ad(sing(u,ps),ad(dbl(u,v,pt),dbl(ps,pt,p)))))
 app=lambda x:exD(p,ad(r(x,p),pair));NA=lambda x:allD(u,allD(v,neg(app(x))))
 well=lambda x,y:allD(p,allD(u,allD(v,i(ad(r(x,p),pair),ad(r(y,u),r(y,v))))))
 NR,NS=NA(row),NA(s);Sub=allD(u,allD(v,i(app(s),app(row))));WS=well(s,sc)
 P0=G['definitions']['P0_bound11'];P=allD(s,allD(sc,i(WS,i(Sub,P0))))
 Empty=allD(p,neg(r(row,p)));Well=well(row,support)
 Body=ad(D(support),ad(Well,ad(P,NR)));Row=ad(D(row),ex(support,Body))
 assert G['definitions']['NoApp']==NR and G['definitions']['BoundNoApp']==NS
 assert G['definitions']['Empty_r']==Empty and G['definitions']['WitnessWell']==Well
 defs={**G['definitions'],'SubsetOtherOriginal':Sub,'OtherWell':WS,'P_row3':P,'P_support_body':Body,'P_row_body':Row}
 assert c['definitions']==defs
 # Reconstruct the imported subset proof from its own term pool, not its generator.
 mp={}
 for j,t in enumerate(S['terms']):
  key=tuple(t) if t[0] in ('NUM','VAR') else (t[0],mp[t[1]],mp[t[2]])
  mp[j]=pool[key]
 old=next(x for x in S['templates'] if x['name']=='emptyRelationSupportedSubsetClosureFixed')
 new=copy.deepcopy(old)
 for field in ('parameters',):new[field]=[mp[x] for x in new[field]]
 new['output']=mp[new['output']]
 for field in ('guards','disequalities'):new[field]=[[mp[a],mp[b]] for a,b in new[field]]
 for rr in new['proof']:
  rr['formula']=mp[rr['formula']];args=rr['args'];kind=rr['rule']
  if kind=='CALL':rr['args']=[args[0],[mp[x] for x in args[1]],args[2]]
  elif kind in ('MP','CODE_ALIAS_R00'):pass
  elif kind=='GEN':rr['args']=[mp[args[0]],args[1]]
  elif kind=='R8':rr['args']=[*[mp[x] for x in args[:4]],args[4]]
  else:rr['args']=[mp[x] for x in args]
 assert c['templates'][104]==new
 assert new['output']==i(NR,allD(s,allD(sc,i(WS,i(Sub,NS)))))
 names=['emptyInitialRelationHasPFixed','emptySupportedPRelationExistsFixed'];assert c['roots']==names
 roots=c['templates'][-2:]
 assert [x['name'] for x in roots]==names
 assert [x['output'] for x in roots]==[i(NR,P),ex(row,Row)]
 @lru_cache(None)
 def fv(j):
  t=ts[j]
  if t[0]=='NUM':assert t[1]==1;return frozenset()
  if t[0]=='I':return fv(t[1])|fv(t[2])
  if t[0]=='Q':assert ts[t[1]][0]=='NUM';return fv(t[2])-{ts[t[1]][1]}
  assert t[0]=='R' and ts[t[1]][0]==ts[t[2]][0]=='NUM';return frozenset((ts[t[1]][1],ts[t[2]][1]))
 assert fv(P0)=={1,11} and fv(P)=={1,3}
 assert fv(roots[0]['output'])=={1,3} and fv(roots[1]['output'])=={1}
 guardset={frozenset(p) for p in new['disequalities']}|{frozenset(p) for p in next(x for x in G['templates'] if x['name']=='emptyInitialRelationHasP0Fixed')['disequalities']}
 assert len(guardset)==151
 for root in roots:
  assert not(root['parameters'] or root['guards'])
  assert len(root['disequalities'])==151 and {frozenset(p) for p in root['disequalities']}==guardset
  assert all(ts[a][0]==ts[b][0]=='NUM' and ts[a][1]!=ts[b][1] for a,b in root['disequalities'])
 done,sizes,depths,counts=replay(c)
 # Verify the particular witness calls lie on the endpoint dependency path.
 reached=set()
 def visit(name,j):
  if (name,j) in reached:return
  reached.add((name,j));rr=done[name]['proof'][j]
  if rr['rule']=='CALL':visit(rr['args'][0],done[rr['args'][0]]['endpoint'])
  elif rr['rule']=='MP':
   for j0 in rr['args']:visit(name,j0)
  elif rr['rule']=='GEN':visit(name,rr['args'][1])
  elif rr['rule']=='CODE_ALIAS_R00':visit(name,rr['args'][0])
 visit(names[-1],done[names[-1]]['endpoint'])
 for callee,args,conclusion in [('asDomainNonempty',[d,support,w],ex(support,D(support))),('asDomainEmptyAxiom',[d,row,p,w],ex(row,ad(D(row),Empty)))]:
  rows=[(j,rr) for j,rr in enumerate(done[names[-1]]['proof']) if rr['rule']=='CALL' and rr['args'][0]==callee]
  assert len(rows)==1
  j,rr=rows[0];assert rr['args']==[callee,args,[]] and rr['formula']==conclusion and (names[-1],j) in reached
 assert {'emptyInitialRelationHasP0Fixed','emptyRelationSupportedSubsetClosureFixed','conditionalExistentialMapWithVacuity'} <= {x[0] for x in reached}
 return {'templates':len(done),'terms':len(ts),'imported_subset_rows':len(new['proof']),'guard_count':151,'guard_union_exact':True,'root_free_labels':[[1,3],[1]],'P0_free_labels':[1,11],'roots':{n:{'rows':len(done[n]['proof']),'tree_nodes':sizes[n],'tree_depth':depths[n]} for n in names},'new_GEN_count':sum(rr['rule']=='GEN' for x in roots for rr in x['proof']),'witness_sources_reachable':True}
result=check(C);negative=[]
for mode in ['drop_P0','reverse_sub','wrong_quantifier','wrong_support_witness','wrong_empty_witness','drop_noapp','open_hyp','wrong_GEN','corrupt_import']:
 b=copy.deepcopy(C);by={x['name']:x for x in b['templates']};a=by[b['roots'][0]];z=by[b['roots'][1]];ts=b['terms'];pool={tuple(t):j for j,t in enumerate(ts)}
 if mode=='drop_P0':b['definitions']['P0_bound11']=b['definitions']['BoundNoApp']
 elif mode=='reverse_sub':b['definitions']['SubsetOtherOriginal']=b['definitions']['NoApp']
 elif mode=='wrong_quantifier':a['output']=b['definitions']['P_row3']
 elif mode=='wrong_support_witness':next(rr for rr in z['proof'] if rr['rule']=='CALL' and rr['args'][0]=='asDomainNonempty')['args'][1][1]=pool['NUM',11]
 elif mode=='wrong_empty_witness':next(rr for rr in z['proof'] if rr['rule']=='CALL' and rr['args'][0]=='asDomainEmptyAxiom')['args'][1][1]=pool['NUM',11]
 elif mode=='drop_noapp':z['output']=ts[z['output']][1]
 elif mode=='open_hyp':z['proof'][0]['rule']='HYP'
 elif mode=='wrong_GEN':next(rr for rr in z['proof'] if rr['rule']=='GEN')['args'][0]=pool['NUM',11]
 else:b['templates'][104]['proof'][0]['rule']='HYP'
 try:check(b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
# Remove representative required guards; replay independently tests inheritance.
indices=sorted(set([0,1,25,50,75,100,125,150]))
for j in indices:
 b=copy.deepcopy(C);del b['templates'][-1]['disequalities'][j]
 try:replay(b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append('drop_guard_'+str(j))
 else:raise AssertionError(j)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_EMPTY_P_DOMAIN_PASS','certificate_sha256':CP,'gamma_parent_sha256':GP,'subset_sha256':SP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'result':result,'negative_controls':negative,'scope':'Actual empty initial supported relation in P=sub(P0). No U, cardinal D, J, Zero or full Q result.'}
out=H/'native-empty-p-domain-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
