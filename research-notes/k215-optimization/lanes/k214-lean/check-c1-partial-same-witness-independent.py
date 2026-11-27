"""Independent exact partial C1 same-witness assembly audit.
Reuse accepted independent replay code, never producer generation code.
"""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
OWN=Path(__file__).resolve().parent;CHECKER=Path(__file__).resolve();TOTALSTART=time.monotonic()
cp=OWN/'check-c1-compose-fun-independent.py';CPPIN='771f1db39759d27db117a359871e54a85b3e9628d56e65ddf49af839b9273df7'
assert hashlib.sha256(cp.read_bytes()).hexdigest()==CPPIN
ce={'__file__':str(cp)};exec(compile(cp.read_text(encoding='utf-8-sig').split('negative=[]')[0],str(cp),'exec'),ce)
globals().update({k:v for k,v in ce.items()if k not in('__file__','__builtins__','OWN','CHECKER')})
# Reuse only the positive independent C1 premise/support replay, including all
# native parents and the exact numeric R00 collision used by its witness parent.
qp=W/'lanes/q-machine/viable-alternative/review_c1_canonical_premise_and_support.py';QPIN='669584bc9bf583fdcc9f9d77e4b8b756803f8712d9e8453896c446d9b617e39a'
assert hashlib.sha256(qp.read_bytes()).hexdigest()==QPIN
qe={'__file__':str(qp)};exec(compile(qp.read_text().split('negative=[]')[0],str(qp),'exec'),qe)
LP='7469e9f8642fec4f0ffbef9eec5d306eb18c22f73e5b283ddab354ac1af3d4df'
LINK=load(K/'native-c1-partial-canonical-same-witness-linked-certificate.json',LP)
NP='c8881e920b5d4b49f85cc07e6a0959df5c1fde2ea2bea6c6cf484c3e3d6f025a';assert hashlib.sha256((K/'native-c1-partial-canonical-same-witness-proof.txt').read_bytes()).hexdigest()==NP
assert hashlib.sha256((K/'recheck_native_c1_partial_same_witness.py').read_bytes()).hexdigest()=='27ad597833dc7c88639538bda4aa4dfac615ebd834852dcc789c1f9fdfd51227'
HP='5c5c908517c9e7beafef2136cc659a780dafe8d11eb646ed0fe0ef432b3f147d';HC=load(K/'native-c1-partial-witness-helpers-certificate.json',HP)
BASEPIN='e9e2f0107287a077b5428bdc21e492343ba2fad43567146134e6eb3d253b017d';BASE=load(K/'native-c2-existential-assembly-helpers-certificate.json',BASEPIN)
assert len(BASE['templates'])==103 and len(HC['templates'])==108 and HC['templates'][:103]==BASE['templates']and HC['terms'][:len(BASE['terms'])]==BASE['terms']and HC['parent_certificate_sha256']==BASEPIN
assert HC['source_pin']==P['source_pin']and not any(r['rule']in('HYP','SUBST','CODE_ALIAS_R00')for s in HC['templates']for r in s['proof'])
certs['partial_helpers']=HC;maps['partial_helpers']=canon(HC['terms']);verified['partial_helpers'],_,_,hcounts=replay(HC);allowed['partial_helpers']=set(HC['roots'])|{'nativeC2ConditionalExists','composition'}
SC=qe['C']['support'];certs['partial_support']=SC;maps['partial_support']=canon(SC['terms']);verified['partial_support']=qe['proved']['support'];allowed['partial_support']=set(SC['roots'])
# Recover the complete old and canonical witness bodies from their source scopes.
Do,ex28=conj(exists(oldout,27));Bo=exists(ex28,28);oldbundle,oldgraphs=conj(Bo)
Ds,z=conj(oldbundle);Wo,z=conj(z);Po,z=conj(z);Uo,z=conj(z);Classo,z=conj(z);Emptyo,Noappo=conj(z)
assert(Do,Ds,Wo,Po,Uo)==tuple(om[t]for t in(6544,6548,6563,7415,18676))
assert conj(oldgraphs)==(ofun,ocompose)and Bo==om[O['definitions']['Composition_support_body']]
Dn,nex28=conj(exists(sm[9426],27));Dsn,z=conj(exists(nex28,28));Wn,z=conj(z);Pn,z=conj(z);Un,z=conj(z);Fn,Cn=conj(z)
assert(Dn,Dsn,Wn,Pn,Un,Fn,Cn)==tuple(sm[t]for t in(589,594,2210,7079,9325,9385,9402))
Ex=lambda x,a:neg(q(x,neg(a)))
Bn=And(Dsn,And(Wn,And(Po,And(Uo,And(Fn,Cn)))))
Eo,En=Ex(28,Bo),Ex(28,Bn);Ro,Rn=And(Do,Eo),And(Dn,En);Old,New=Ex(27,Ro),Ex(27,Rn)
assert Old==oldout and Ro==om[O['definitions']['Composition_row_body']]
assert fv(Do)=={1,27}and fv(Po)==fv(Uo)=={1,27}and fv(New)=={1,17,21,23,25}
assert Po!=Pn and Uo!=Un
Hcanon=And(sm[284],sm[8258]);assert fv(Hcanon)=={1,17,19,23}
premise=qe['C']['link'];pm=canon(premise['terms']);assert pm[premise['output']]==i(Hcanon,Old)
# The checked saved proof streams have well-formed unused suffix terms. Exact
# pinned bytes are retained; all term nodes and proof references are validated.
for packet in(premise,L,FL):
 seen=set()
 for idx,t in enumerate(packet['terms']):
  assert tuple(t)not in seen;seen.add(tuple(t))
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0
  else:assert t[0]in('I','Q','R','E')and len(t)==3 and all(type(v)is int and 0<=v<idx for v in t[1:])
Smap=i(And(Do,And(Ds,Wo)),And(Dn,And(Dsn,Wn)));Fmap=i(ofun,Fn);Cmap=i(ocompose,Cn)
hm=maps['partial_helpers'];defs={'OldDomain27':Do,'CanonicalDomain27':Dn,'OldSupportBody28':Bo,'PartiallyCanonicalSupportBody28':Bn,'SupportMap':Smap,'FunMap':Fmap,'ComposeMap':Cmap,'OldP27':Po,'OldU27':Uo}
assert {k:hm[v]for k,v in HC['definitions'].items()}==defs
new=HC['templates'][103:]
assert [len(s['proof'])for s in new]==[2033,293,116,9,29]
assert [len(s['disequalities'])for s in new]==[0,0,0,3,5]
for s in new:
 assert not s['guards']
 for u,v in s['disequalities']:assert HC['terms'][u][0]==HC['terms'][v][0]=='NUM'and HC['terms'][u][1]!=HC['terms'][v][1]
s=new[0];assert not s['parameters']and hm[s['output']]==chain(Smap,Fmap,Cmap,Do,Bo,Bn)
s=new[1];d0,d1,e0,e1=[hm[v]for v in s['parameters']];assert hm[s['output']]==chain(i(d0,d1),i(d0,i(e0,e1)),And(d0,e0),And(d1,e1))
s=new[2];xx,aa,bb=[hm[v]for v in s['parameters']];EX=lambda x,a:neg(mk('Q',x,neg(a)))
assert hm[s['output']]==i(mk('Q',xx,i(aa,bb)),i(EX(xx,aa),EX(xx,bb)))
assert not new[3]['parameters']and hm[new[3]['output']]==i(Do,q(28,Do))
assert not new[4]['parameters']and hm[new[4]['output']]==i(Do,Dn)
s=verified['partial_helpers']['nativeC2ConditionalExists'];hh,xx,aa,bb=[hm[v]for v in s['parameters']]
assert not s['guards']and not s['disequalities']and hm[s['output']]==chain(i(hh,mk('Q',xx,hh)),mk('Q',xx,i(hh,i(aa,bb))),hh,EX(xx,aa),EX(xx,bb))
assert native('partial_support','actualC1WitnessSupportToCanonicalSupport',[])==Smap
saved={'premise':i(Hcanon,Old),'fun':Fmap,'compose':Cmap}
PINS={'premise':qe['spec']['link'][1],'fun':FLP,'compose':ce['LP'],'support':qe['spec']['support'][1],'helpers':HP}
DEFS={'CanonicalPremise':Hcanon,'OriginalSameWitness':Old,'PartiallyCanonicalSameWitness':New,'OldDomain27':Do,'CanonicalDomain27':Dn,'OldSupportBody28':Bo,'PartialSupportBody28':Bn,'RetainedOldP27':Po,'RetainedOldU27':Uo,'NeededCanonicalP7079':Pn,'NeededCanonicalU9325':Un}

def check(c):
 assert c['parent_pins']==PINS and len(c['proof'])==23
 ts=c['terms'];assert len(set(map(tuple,ts)))==len(ts)
 for j,t in enumerate(ts):
  if t[0]=='NUM':assert len(t)==2 and type(t[1])is int and t[1]>=0
  else:assert t[0]in('I','Q','R','E')and len(t)==3 and all(type(v)is int and 0<=v<j for v in t[1:])
 m=canon(ts);assert {k:m[v]for k,v in c['definitions'].items()}==DEFS;rows=[]
 for j,r in enumerate(c['proof']):
  args=r['args']
  if r['rule']=='CALL':
   alias=r['parent']
   if alias in saved:assert r['export']=='closed_'+alias and not args;f=saved[alias]
   else:assert alias in('support','helpers');f=native('partial_'+alias,r['export'],[m[v]for v in args])
  elif r['rule']=='MP':
   assert len(args)==2 and all(type(v)is int and 0<=v<j for v in args);a,b=imp(rows[args[0]]);assert a==rows[args[1]];f=b
  else:
   assert r['rule']=='GEN'and len(args)==2;z,k=args;assert type(k)is int and 0<=k<j and ct[m[z]][0]=='NUM';f=mk('Q',m[z],rows[k])
  assert f==m[r['formula']];rows.append(f)
 assert c['endpoint']==22 and rows[-1]==m[c['output']]==i(Hcanon,New)
 return rows
rows=check(LINK);gens=[(j,LINK['terms'][r['args'][0]][1])for j,r in enumerate(LINK['proof'])if r['rule']=='GEN'];assert gens==[(7,28),(17,27)]
assert rows[6]==i(Do,i(Bo,Bn))
# Locate the exact inner, row and outer maps consumed on the route to the root.
for want in(i(Do,i(Eo,En)),i(Ro,Rn),i(Old,New)):assert want in rows
negative=[]
def reject(c,label,fn):
 assert time.monotonic()-TOTALSTART<25
 try:fn(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for mode in('P','U','drop_premise','wrong_witness','old_support_only','HYP','SUBST','invented_export','GEN28','GEN27','selfMP'):
 c=copy.deepcopy(LINK)
 if mode in('P','U'):c['definitions']['RetainedOld'+mode+'27']=c['definitions']['NeededCanonical'+('P7079'if mode=='P'else'U9325')]
 elif mode=='drop_premise':c['output']=c['definitions']['PartiallyCanonicalSameWitness']
 elif mode=='wrong_witness':c['definitions']['OriginalSameWitness']=c['definitions']['PartiallyCanonicalSameWitness']
 elif mode=='old_support_only':c['definitions']['PartialSupportBody28']=c['definitions']['OldSupportBody28']
 elif mode in('HYP','SUBST'):c['proof'][0]['rule']=mode
 elif mode=='invented_export':c['proof'][0]['export']='assumed_full_C1'
 elif mode.startswith('GEN'):c['proof'][7 if mode=='GEN28' else 17]['args'][0]=next(j for j,t in enumerate(c['terms'])if t==['NUM',29])
 else:j,r=next((j,r)for j,r in enumerate(c['proof'])if r['rule']=='MP');r['args'][0]=j
 reject(c,mode,check)
for alias in PINS:
 c=copy.deepcopy(LINK);c['parent_pins'][alias]='0'*64;reject(c,'pin_'+alias,check)
 c=copy.deepcopy(LINK);next(r for r in c['proof']if r.get('parent')==alias)['rule']='HYP';reject(c,'unpaid_'+alias,check)
for idx in range(103,108):
 c=copy.deepcopy(HC);c['templates'][idx]['output']=c['templates'][idx-1]['output'];reject(c,'helper_endpoint_'+str(idx),replay)
for idx in(106,107):
 for mode in('guard','selfMP'):
  c=copy.deepcopy(HC);s=c['templates'][idx]
  if mode=='guard':del s['disequalities'][0]
  else:j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='MP');r['args'][0]=j
  reject(c,'helper_'+str(idx)+'_'+mode,replay)
# Whole output mutations alter the actual conclusion, not just definition labels.
for tag,body in [('P',And(Dsn,And(Wn,And(Pn,And(Uo,And(Fn,Cn)))))),('U',And(Dsn,And(Wn,And(Po,And(Un,And(Fn,Cn))))))]:
 c=copy.deepcopy(LINK);ts=c['terms'];pool2={tuple(t):j for j,t in enumerate(ts)}
 @lru_cache(None)
 def put(j):
  t=ct[j];v=t if t[0]=='NUM'else(t[0],put(t[1]),put(t[2]))
  if v not in pool2:pool2[v]=len(ts);ts.append(list(v))
  return pool2[v]
 c['output']=put(i(Hcanon,Ex(27,And(Dn,Ex(28,body)))));c['proof'][-1]['formula']=c['output'];reject(c,'actual_canonical_'+tag+'_conclusion',check)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_PARTIAL_C1_SAME_WITNESS_NATIVE_PASS','certificate_sha256':LP,'note_sha256':NP,'checker_sha256':hashlib.sha256(CHECKER.read_bytes()).hexdigest(),'reused_independent_compose_fun_reader_sha256':CPPIN,'reused_independent_premise_support_reader_sha256':QPIN,'helper_pin':HP,'helper_prefix_pin':BASEPIN,'parent_pins':PINS,'nested_premise_native_counts':{k:v['templates']for k,v in qe['native_counts'].items()},'nested_compose_fun_native_counts':{k:len(v)for k,v in ce['verified'].items()if not k.startswith('partial_')},'new_helper_templates':108,'new_helper_rows':[2033,293,116,9,29],'new_helper_guards':[0,0,0,3,5],'link_rows':23,'GEN_rows':gens,'canonical_premise_source':[284,8258],'old_support_body':34383,'retained_old_P_U':[7415,18676],'not_supplied_canonical_P_U':[7079,9325],'canonical_fields':[589,594,2210,9385,9402],'same_witness_binders':[27,28],'old_P_U_free_labels':[1,27],'result_free_labels':[1,17,21,23,25],'inherited_numeric_alias':'Only exact R(0,0) numeric code=1 in the previously accepted witness parent; no semantic alias, and no new alias in108 helpers or23link rows.','negative_controls':negative,'seconds':time.monotonic()-TOTALSTART,'scope':'Exact same Ex27/Ex28 partial C1 output with literal old P/U retained. No full P/U, C1/X0, arithmetic resource or kernel claim. Later C1/C2 label-comparison discussion is outside this assembly audit.'}
assert report['seconds']<25
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with(OWN/'c1-partial-same-witness-independent-check.json').open('xb')as f:f.write(raw)
print(json.dumps(report,indent=2))
