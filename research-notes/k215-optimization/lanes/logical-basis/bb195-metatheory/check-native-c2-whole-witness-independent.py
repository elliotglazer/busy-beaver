"""Independent finite native reconstruction review, not a permutation rule."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
START=time.monotonic();H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus'
CP='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad';OP='32968b6cfcc4972141ecd02636ae3c2d004b4a02dab300dca65abe5e38be700a';PP='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36';TP='7d6e3ad7969b887213dcbbad26d792fdf820af6a224ceb5460a3ed7ac602a81a';RPIN='f2a4662f9955d27d91e9d513a55261550c31831c0d07728f3afeb1b0a4f799d6'
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<=3*1024*1024 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load(K/'native-c2-whole-witness-coordinate-certificate.json',CP);O=load(W/'review/q218-u-integration/native-empty-source-typed-u-constant-map-certificate.json',OP);P=load(H/'native-r-only-library-q218.json',PP);TC=load(E/'native-actual-c2-total-conversion-certificate.json',TP);RC=load(E/'native-actual-c2-range-conversion-certificate.json',RPIN)
assert len(C['templates'])==140 and C['templates'][:95]==P['templates'] and C['terms'][:len(P['terms'])]==P['terms'] and C['parent_certificate_sha256']==PP and C['source_witness_sha256']==OP
assert sorted({t[1] for t in P['terms'] if t[0]=='NUM'})==[0,1]
ct=[];pool={};bt=[];bp={}
u=H/'check-native-actual-c2-constant-edge-independent.py';assert hashlib.sha256(u.read_bytes()).hexdigest()=='b0628b645f966ba14a218e24766edd2e490e5dcb879f9b115598949196f07711'
names={'mk','canon','imp','conj','allguard','exists','bind','db','fv','bound'}
exec(compile(ast.Module(body=[n for n in ast.parse(u.read_text()).body if isinstance(n,ast.FunctionDef) and n.name in names],type_ignores=[]),str(u),'exec'))
num=lambda n:mk('NUM',n);F=num(1);i=lambda a,b:mk('I',a,b);q=lambda x,a:mk('Q',num(x),a);neg=lambda a:i(a,F);And=lambda a,b:neg(i(a,neg(b)))
cm=canon(C['terms']);om=canon(O['terms']);pm=canon(P['terms']);tm=canon(TC['terms']);rm=canon(RC['terms']);assert len(set(cm))==len(cm)
sigma={11:17,17:11,12:20,20:12,34:19,19:34,3:22,22:3,14:23,23:14}
assert C['coordinate_transpositions']==[[11,17],[12,20],[34,19],[3,22],[14,23]] and 0 not in sigma and 1 not in sigma
# Independently construct transformed DAG identities, then locate them in C.
trans=[]
for t in O['terms']:
 if t[0]=='NUM':trans.append(mk('NUM',sigma.get(t[1],t[1])))
 elif t[0]=='VAR':trans.append(mk(*t))
 else:assert t[0] in ('I','Q','R','E');trans.append(mk(t[0],trans[t[1]],trans[t[2]]))
ci={j:k for k,j in enumerate(cm)};mapping=[ci[j] for j in trans]
assert mapping[:len(P['terms'])]==list(range(len(P['terms'])))
generic={s['name']:s for s in P['templates']};newby={s['name']:s for s in C['templates']}
namemap={s['name']:s['name'] if s['name'] in generic else 'c2Coordinates_'+s['name'] for s in O['templates']}
assert C['descendant_name_map']=={a:b for a,b in namemap.items() if a!=b}
assert len(C['descendant_name_map'])==45 and len(set(namemap.values()))==len(namemap)
rows_checked=0;call_orders=0;aliases=0
for s in O['templates']:
 if s['name'] in generic:assert s==generic[s['name']];continue
 expected=copy.deepcopy(s);expected['name']=namemap[s['name']]
 for field in ('parameters',):expected[field]=[mapping[j] for j in s[field]]
 for field in ('guards','disequalities'):expected[field]=[[mapping[j] for j in a] for a in s[field]]
 expected['output']=mapping[s['output']]
 for r,oldr in zip(expected['proof'],s['proof']):
  k=oldr['rule'];a=oldr['args'];r['formula']=mapping[oldr['formula']]
  if k in ('MP','CODE_ALIAS_R00'):r['args']=copy.deepcopy(a);aliases+=k=='CODE_ALIAS_R00'
  elif k=='GEN':r['args']=[mapping[a[0]],a[1]]
  elif k=='CALL':
   assert len(a)==3;r['args']=[namemap[a[0]],[mapping[j] for j in a[1]],copy.deepcopy(a[2])];call_orders+=1
  elif k=='R8':assert len(a)==5;r['args']=[*[mapping[j] for j in a[:4]],copy.deepcopy(a[4])]
  else:assert k in ('H1','H2','H3','H4','H5','H6','SYM','GATE_Q218');r['args']=[mapping[j] for j in a]
  rows_checked+=1
 assert expected==newby[namemap[s['name']]],s['name']
assert rows_checked==22124 and call_orders==8375 and aliases==1
assert C['definitions']=={name:mapping[j] for name,j in O['definitions'].items()}
rootname=namemap[O['roots'][0]];assert C['roots']==[rootname];root=newby[rootname]
assert not root['parameters'] and not root['guards']
for a,b in root['disequalities']:assert C['terms'][a][0]==C['terms'][b][0]=='NUM' and C['terms'][a][1]!=C['terms'][b][1]
# Literal final endpoint, preserving one row22/support23 witness and all fields.
prem,out=imp(cm[root['output']]);assert prem==cm[C['definitions']['EmptyClass_X11']] and fv(prem)=={1,17}
row=exists(out,22);assert row==cm[C['definitions']['Constant_row_body']]
dr,exs=conj(row);sup=exists(exs,23);oldbody,extra=conj(sup);assert oldbody==cm[C['definitions']['PUEmptyClass_support_body']]
props=[];j=oldbody
for _ in range(6):a,j=conj(j);props.append(a)
props.append(j)
assert len(props)==7
# The actual fields D23,Well,P,U,Class,EmptyClass,NoApp are kept, in order.
assert props[2:]==[cm[C['definitions'][name]] for name in ('P_row3','U_row3','Class_row3','EmptyClass_row3','NoApp_empty3')]
fun,edges=conj(extra);assert fun==cm[C['definitions']['Fun_h3_X11_Y12']] and edges==cm[C['definitions']['Constant_h3_X11_y34']]
assert fv(dr)=={1,22} and fv(props[0])=={1,23} and fv(props[1])=={1,22,23}
assert all(fv(x)=={1,22} for x in props[2:]) and fv(fun)=={1,17,20,22} and fv(edges)=={1,17,19,22}
frange,ftotal=conj(fun)
assert frange==rm[RC['definitions']['OldFixedRange22X17Y20']] and ftotal==tm[TC['definitions']['OldFixedTotal22X17Y20']]
assert fv(cm[root['output']])=={1,17,19,20}
# Replaying the actual native rows is essential: relabeling is not a rule.
rp=H/'check-native-irreflexivity-r00.py';R00PIN='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89';assert hashlib.sha256(rp.read_bytes()).hexdigest()==R00PIN
body=[]
for n in ast.parse(rp.read_text()).body:
 if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Tuple):break
 body.append(n)
env={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay_alias']
done,sizes,depths,counts=replay(C);assert len(done)==140
negative=[]
def reject(b,label):
 assert time.monotonic()-START<25
 try:replay(b)
 except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('corruption accepted',label))
for k in (0,1,25,50,75,100,125,150,175,200,225,len(root['disequalities'])-1):
 b=copy.deepcopy(C);del b['templates'][-1]['disequalities'][k];reject(b,'removed_root_guard_'+str(k))
for mode in ('drop_EmptyClass_premise','missing_CALL_order_field','wrong_private_CALL','GEN23_to22','wrong_H3_order','wrong_H5_order','alias_to_zero','open_HYP','invented_PERMUTE','self_MP','split_support_binder'):
 b=copy.deepcopy(C);r=b['templates'][-1];ts=b['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
 def term(*a):
  if a not in ix:ix[a]=len(ts);ts.append(list(a))
  return ix[a]
 if mode=='drop_EmptyClass_premise':r['output']=ts[r['output']][2]
 elif mode=='missing_CALL_order_field':next(z for z in r['proof'] if z['rule']=='CALL')['args'].pop()
 elif mode=='wrong_private_CALL':
  z=next(z for z in r['proof'] if z['rule']=='CALL' and z['args'][0].startswith('c2Coordinates_'));z['args'][0]=z['args'][0][len('c2Coordinates_'):]
 elif mode=='GEN23_to22':next(z for z in r['proof'] if z['rule']=='GEN' and ts[z['args'][0]]==['NUM',23])['args'][0]=ix['NUM',22]
 elif mode in ('wrong_H3_order','wrong_H5_order','alias_to_zero'):
  rule={'wrong_H3_order':'H3','wrong_H5_order':'H5','alias_to_zero':'CODE_ALIAS_R00'}[mode];z=next(z for a in b['templates'][95:] for z in a['proof'] if z['rule']==rule)
  if mode=='wrong_H3_order':z['args'][1],z['args'][2]=z['args'][2],z['args'][1]
  elif mode=='wrong_H5_order':z['args'].reverse()
  else:z['formula']=ix['NUM',0]
 elif mode in ('open_HYP','invented_PERMUTE'):r['proof'][0]['rule']='HYP' if mode=='open_HYP' else 'PERMUTE'
 elif mode=='self_MP':
  n,z=next((n,z) for n,z in enumerate(r['proof']) if z['rule']=='MP');z['args'][0]=n
 else:
  # Keep the same matrix but bind an unrelated support coordinate24, so the
  # promised Ex23 witness no longer binds its occurrences. No global rewrite.
  support=cm[C['definitions']['Constant_support_body']]
  sup_idx=ci[support];newex=term('I',term('Q',term('NUM',24),term('I',sup_idx,ix['NUM',1])),ix['NUM',1])
  dr_idx=ci[dr];newrow=term('I',term('I',dr_idx,term('I',newex,ix['NUM',1])),ix['NUM',1])
  newout=term('I',term('Q',ix['NUM',22],term('I',newrow,ix['NUM',1])),ix['NUM',1])
  r['output']=term('I',ci[prem],newout);r['proof'][r['endpoint']]['formula']=r['output']
 reject(b,mode)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_ACTUAL_WHOLE_C2_WITNESS_PASS','certificate_sha256':CP,'source_witness_sha256':OP,'parent_sha256':PP,'range_certificate_sha256':RPIN,'total_certificate_sha256':TP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'native_reader_sha256':R00PIN,'generic_templates_unchanged':95,'rebuilt_templates':45,'rebuilt_rows_checked':rows_checked,'CALL_order_fields_preserved':call_orders,'R00_alias_rows':aliases,'templates_replayed':len(done),'root':rootname,'root_rows':len(root['proof']),'root_guard_count':len(root['disequalities']),'same_Ex22_Ex23_bundle':True,'exact_Range_Total_old_interfaces':True,'endpoint_free_labels':[1,17,19,20],'tree_nodes':sizes[rootname],'tree_depth':depths[rootname],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Actual whole constant witness at requested outer coordinates; internal old P/U binders still permuted. No generic relabel inference, complete hygiene or full C2/X0.'}
assert report['seconds']<25
out=H/'native-c2-whole-witness-independent-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
