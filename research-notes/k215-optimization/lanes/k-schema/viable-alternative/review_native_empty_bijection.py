"""Independent compact audit of the exact empty-bijection endpoint."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';E=W/'lanes/equality-seed/full-q-n-calculus'
prior=H/'review_native_empty_relation_steps.py'
assert hashlib.sha256(prior.read_bytes()).hexdigest()=='c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1'
# Reuse our independently audited native reader, stopping before its old test suite.
prefix=prior.read_text().split("SUBPIN=")[0]
env={'__file__':str(prior)};exec(compile(prefix,str(prior),'exec'),env)
replay=env['ns']['replay'];P=env['P'];PP=env['PP']
CP='1e6569cbc2f0de5d053c8e38c482e37e9f1c42b85e7f86184ec407bf14c048cc'
def load(p,pin):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(E/'native-empty-bijection-certificate.json',CP)
source=W/'lanes/equality-seed/full-q/concrete-interpretation/arithmetic-formulas.txt'
assert hashlib.sha256(source.read_bytes()).hexdigest()=='3eb5c54edeb7bbf70601c9749cb4227bdd510388d40481be2f153fd16746f5bd'
note=E/'native-empty-bijection-proof.txt';NP=hashlib.sha256(note.read_bytes()).hexdigest();assert NP.startswith('d6dbfee8')

def check(c):
 assert c['parent_certificate_sha256']==PP and c['templates'][:109]==P['templates']
 assert c['terms'][:len(P['terms'])]==P['terms'] and len(c['templates'])==110
 ts=c['terms'];pool={tuple(t):j for j,t in enumerate(ts)}
 n=lambda a:pool['NUM',a];op=lambda k,a,b:pool[k,a,b]
 i=lambda a,b:op('I',a,b);r=lambda a,b:op('R',a,b);q=lambda a,b:op('Q',a,b)
 neg=lambda a:i(a,n(1));ad=lambda a,b:neg(i(a,neg(b)));iff=lambda a,b:ad(i(a,b),i(b,a));ex=lambda x,a:neg(q(x,neg(a)))
 d,w,f,support,p,u,v,ps,pt,k,probe,X,Y,j=map(n,(1,2,3,4,5,6,7,8,9,10,100,11,12,13))
 D=lambda x:q(w,i(r(d,w),r(x,w)));allD=lambda x,a:q(x,i(D(x),a));exD=lambda x,a:ex(x,ad(D(x),a))
 eq=lambda a,b:ad(q(probe,iff(r(a,probe),r(b,probe))),q(probe,iff(r(probe,a),r(probe,b))))
 sing=lambda x,z:allD(k,iff(r(z,k),eq(k,x)))
 dbl=lambda x,y,z:allD(k,iff(r(z,k),i(neg(eq(k,x)),eq(k,y))))
 pair=lambda x,y:exD(ps,exD(pt,ad(sing(x,ps),ad(dbl(x,y,pt),dbl(ps,pt,p)))))
 app=lambda row,x,y:exD(p,ad(r(row,p),pair(x,y)))
 Fuv,Fuj,Fjv=app(f,u,v),app(f,u,j),app(f,j,v)
 Xu,Yv=app(X,u,u),app(Y,v,v)
 NF=allD(u,allD(v,neg(Fuv)));NX=allD(u,neg(Xu));NY=allD(v,neg(Yv))
 Range=allD(u,allD(v,i(Fuv,ad(Xu,Yv))))
 Unique=allD(j,i(Fuj,eq(j,v)))
 Total=allD(u,i(Xu,exD(v,ad(Fuv,Unique))))
 Inj=allD(u,allD(v,i(Fuv,allD(j,i(Fjv,eq(j,u))))))
 Onto=allD(v,i(Yv,exD(u,Fuv)));Fun=ad(Range,Total);Bij=ad(Fun,ad(Inj,Onto))
 old={**P['definitions']};assert old['Pair_uvp']==pair(u,v) and old['App_ruv']==Fuv and old['NoApp']==NF
 defs={**old,'App_fuj':Fuj,'App_fjv':Fjv,'Class_Xu':Xu,'Class_Yv':Yv,'EmptyClass_X':NX,'EmptyClass_Y':NY,'Range_fXY':Range,'Unique_fuv':Unique,'TotalUnique_fX':Total,'Injective_f':Inj,'Onto_fY':Onto,'Fun_fXY':Fun,'Bij_fXY':Bij}
 assert c['definitions']==defs
 assert c['labels']=={**P['labels'],'class_X_row':11,'class_Y_row':12,'unique_injective_probe':13}
 sc=c['templates'][-1];name='emptyGraphIsBijectionBetweenEmptyClassesFixed'
 assert c['roots']==[name] and sc['name']==name and sc['output']==i(NF,i(NX,i(NY,Bij)))
 assert not(sc['parameters'] or sc['guards'] or sc['disequalities'])
 @lru_cache(None)
 def fv(t):
  x=ts[t]
  if x[0]=='NUM':assert x[1]==1;return frozenset()
  if x[0]=='I':return fv(x[1])|fv(x[2])
  if x[0]=='Q':assert ts[x[1]][0]=='NUM';return fv(x[2])-{ts[x[1]][1]}
  assert x[0]=='R' and ts[x[1]][0]==ts[x[2]][0]=='NUM';return frozenset((ts[x[1]][1],ts[x[2]][1]))
 assert fv(sc['output'])=={1,3,11,12}
 assert fv(Unique)=={1,3,6,7} and fv(Total)=={1,3,11} and fv(Inj)=={1,3}
 assert fv(Range)=={1,3,11,12} and fv(Onto)=={1,3,12}
 done,sizes,depths,counts=replay(c)
 reached=set();rules=set()
 def visit(name,j):
  if (name,j) in reached:return
  reached.add((name,j));rr=done[name]['proof'][j];kind=rr['rule']
  if kind=='CALL':visit(rr['args'][0],done[rr['args'][0]]['endpoint'])
  else:
   rules.add(kind)
   if kind=='MP':
    for a in rr['args']:visit(name,a)
   if kind=='GEN':visit(name,rr['args'][1])
 visit(name,done[name]['endpoint'])
 assert rules<= {'R8','H1','H6','MP','GEN'}
 return {'templates':len(done),'terms':len(ts),'new_rows':len(sc['proof']),'new_rules':dict(Counter(rr['rule'] for rr in sc['proof'])),'tree_nodes':sizes[name],'tree_depth':depths[name],'max_library_tree_nodes':max(sizes.values()),'reachable_rules':sorted(rules),'free_labels':[1,3,11,12]}
result=check(C);negative=[]
for mode in ['drop_graph_empty','drop_X_empty','drop_Y_empty','wrong_range','wrong_unique','wrong_injective','wrong_onto','wrong_pair','wrong_gen','open_hyp','self_mp','wrong_labels']:
 b=copy.deepcopy(C);ts=b['terms'];sc=b['templates'][-1];defs=b['definitions'];pool={tuple(t):j for j,t in enumerate(ts)}
 def add(k,a,b):
  t=(k,a,b)
  if t not in pool:pool[t]=len(ts);ts.append(list(t))
  return pool[t]
 if mode.startswith('drop_'):
  a,rest=ts[sc['output']][1:];xx,rest2=ts[rest][1:];yy,bij=ts[rest2][1:]
  sc['output']=rest if mode=='drop_graph_empty' else add('I',a,add('I',yy,bij)) if mode=='drop_X_empty' else add('I',a,add('I',xx,bij))
 elif mode=='wrong_range':defs['Range_fXY']=defs['TotalUnique_fX']
 elif mode=='wrong_unique':defs['Unique_fuv']=defs['Range_fXY']
 elif mode=='wrong_injective':defs['Injective_f']=defs['Unique_fuv']
 elif mode=='wrong_onto':defs['Onto_fY']=defs['TotalUnique_fX']
 elif mode=='wrong_pair':defs['Pair_uvp']=defs['App_ruv']
 elif mode=='wrong_gen':next(rr for rr in sc['proof'] if rr['rule']=='GEN')['args'][0]=pool['NUM',13]
 elif mode=='open_hyp':sc['proof'][0]['rule']='HYP'
 elif mode=='self_mp':
  j,rr=next((j,rr) for j,rr in enumerate(sc['proof']) if rr['rule']=='MP');rr['args'][0]=j
 else:b['labels']['unique_injective_probe']=8
 try:check(b)
 except (AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_EMPTY_BIJECTION_PASS','certificate_sha256':CP,'note_sha256':NP,'parent_sha256':PP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'result':result,'negative_controls':negative,'scope':'Conditional expanded Bij only. No supplied graph witness, U, cardinal EqD, zero or final Q interpretation.'}
out=H/'native-empty-bijection-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
