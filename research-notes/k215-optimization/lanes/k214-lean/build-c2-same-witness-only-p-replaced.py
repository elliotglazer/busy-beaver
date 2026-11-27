"""Construct the exact same-witness C2 theorem with only its shallow P field changed."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
OWN=Path(__file__).resolve().parent;DRIVER=Path(__file__).resolve();TOTALSTART=time.monotonic()
ref=OWN/'check-shallow-whole-p-independent.py';WHOLE_READER_PIN='76a754d51f09ccd89e0bbc7f8717020a57a14721a41867446894feeeb167a492'
assert hashlib.sha256(ref.read_bytes()).hexdigest()==WHOLE_READER_PIN
# Positive native replay of every dependency, no receipts, writes or old negatives.
e={'__file__':str(ref)};exec(compile(ref.read_text(encoding='utf-8-sig').split('\nnegative=[]')[0],str(ref),'exec'),e)
globals().update({k:v for k,v in e.items()if k not in('__file__','__builtins__','OWN','DRIVER','TOTALSTART')})
# The supplied C2 witness has one inherited exact numeric R(0,0)=1 alias.
arp=H/'check-native-irreflexivity-r00.py';ALIAS_READER_PIN='bc5e209ec3c4d016b91ce0e02ad5a6f19e0318f4b5e7f564422f33398ddf4c89'
assert hashlib.sha256(arp.read_bytes()).hexdigest()==ALIAS_READER_PIN
ar={'__file__':str(arp)};exec(compile(arp.read_text().split("p=H/'native-irreflexivity-r00-certificate.json'")[0],str(arp),'exec'),ar)
alias_replay=ar['ns']['replay_alias'];done,_,_,_=alias_replay(O)
assert len(done)==140 and hashlib.sha256((K/'native-c2-whole-witness-coordinate-certificate.json').read_bytes()).hexdigest()==OP
aliases=[(s['name'],j)for s in O['templates']for j,row in enumerate(s['proof'])if row['rule']=='CODE_ALIAS_R00'];assert len(aliases)==1
wp={'terms':O['terms'],'schemas':{s['name']:{k:v for k,v in s.items()if k!='proof'}for s in O['templates']},'pin':OP}
name='c2Coordinates_emptySourceHasTypedUConstantMapWitnessFixed';oldtheorem=apply(wp,name,[]);premise,oldout=imp(oldtheorem)
assert oldtheorem==om[32434]and premise==om[30834]and oldout==om[32259]
# Source extraction from the complete original witness, not invented field names.
D22,ex23=conj(exists(oldout,22));body23=exists(ex23,23);bundle,graphs=conj(body23)
D23,rest=conj(bundle);Well,rest=conj(rest);OldP,rest=conj(rest);OldU,rest=conj(rest);Class,rest=conj(rest);Empty,NoApp=conj(rest);Fun,Constant=conj(graphs)
assert OldP==op==om[7415]and OldU==om[18676]and fv(OldP)==fv(np)==fv(OldU)=={1,22}
EX=lambda x,a:neg(q(x,neg(a)))
newbundle=And(D23,And(Well,And(np,And(OldU,And(Class,And(Empty,NoApp))))))
newbody23=And(newbundle,graphs);newout=EX(22,And(D22,EX(23,newbody23)))
@lru_cache(None)
def replace_p(j):
 if j==OldP:return np,1
 t=ct[j]
 if t[0]in('NUM','R'):return j,0
 if t[0]=='I':a,na=replace_p(t[1]);b,nb=replace_p(t[2]);return i(a,b),na+nb
 assert t[0]=='Q';b,nb=replace_p(t[2]);return mk('Q',t[1],b),nb
assert replace_p(oldout)==(newout,1)and replace_p(oldtheorem)==(i(premise,newout),1)
assert fv(newout)==fv(oldout)and fv(i(premise,newout))==fv(oldtheorem)
# Confirm every field and the same original two existential binders by extraction.
nd22,nex23=conj(exists(newout,22));nbody=exists(nex23,23);nbundle,ngraphs=conj(nbody)
nd23,rst=conj(nbundle);nwell,rst=conj(rst);nP,rst=conj(rst);nU,rst=conj(rst);nclass,rst=conj(rst);nempty,nnoapp=conj(rst)
assert(nd22,nd23,nwell,nU,nclass,nempty,nnoapp,ngraphs)==(D22,D23,Well,OldU,Class,Empty,NoApp,graphs)and nP==np
assert OldU!=sm[13199]
# Small local DAG. Existing native proof libraries stay as pinned finite parents.
T=[];tix={}
def tm(k,*xs):
 key=(k,*xs)
 if key not in tix:assert len(T)<50000;tix[key]=len(T);T.append(list(key))
 return tix[key]
@lru_cache(None)
def put(j):
 t=ct[j]
 return tm(*t)if t[0]=='NUM'else tm(t[0],put(t[1]),put(t[2]))
rows=[]
def emit(rule,f,**kw):
 assert len(rows)<50000 and time.monotonic()-TOTALSTART<25
 rows.append(dict(rule=rule,**kw,formula=put(f)));return len(rows)-1
# Each list entry also retains its canonical checked formula during authoring.
forms=[]
def call(alias,export,args=()):
 parent=ops if alias=='ops'else wp;f=apply(parent,export,list(args));j=emit('CALL',f,parent=alias,export=export,args=[put(x)for x in args]);forms.append(f);return j
def importP():
 j=emit('IMPORT_CHECKED_WHOLE_P',i(op,np));forms.append(i(op,np));return j
def MP(p,q):
 a,b=imp(forms[p]);assert a==forms[q];j=emit('MP',b,args=[p,q]);forms.append(b);return j
def GEN(x,p):
 f=q(x,forms[p]);j=emit('GEN',f,args=[put(num(x)),p]);forms.append(f);return j
@lru_cache(None)
def prove(a,b):
 if(a,b)==(op,np):return importP()
 if a==b:return call('ops','gamma0Identity',(a,))
 sa,sb=ct[a],ct[b];assert sa[0]==sb[0]
 if sa[0]=='I':
  p=prove(sb[1],sa[1]);r=prove(sa[2],sb[2]);h=call('ops','gamma0ImplicationCongruence',(sa[1],sb[1],sa[2],sb[2]));return MP(MP(h,p),r)
 assert sa[0]=='Q'and sa[1]==sb[1]and ct[sa[1]][0]=='NUM'
 p=prove(sa[2],sb[2]);g=GEN(ct[sa[1]][1],p);return MP(call('ops','distribution',(sa[2],sb[2],sa[1])),g)
maprow=prove(oldout,newout);assert forms[maprow]==i(oldout,newout)
wrow=call('witness',name);h=call('ops','composition',(premise,oldout,newout));outrow=MP(MP(h,wrow),maprow)
assert forms[outrow]==i(premise,newout)
# Bind the detailed preserved field manifest to original source term indices.
source_id=lambda j:next(k for k,v in enumerate(om)if v==j)
fields={'Domain22':D22,'Domain23':D23,'Well22Support23':Well,'OldP22':OldP,'NewP22':np,'RetainedOldU22':OldU,'Class22':Class,'EmptyClass22':Empty,'NoApp22':NoApp,'Fun22':Fun,'Constant22':Constant}
sourcefields={k:source_id(v)for k,v in fields.items()if k!='NewP22'};sourcefields['NewP22']=11490
DEFS={'OriginalPremise':premise,'OriginalSameWitness':oldout,'PReplacedSameWitness':newout,'OriginalSupportBody23':body23,'PReplacedSupportBody23':newbody23,**fields,'UnprovedCanonicalU13199':sm[13199]}
pins={'witness':OP,'whole_p':CPIN,'ops':ops['pin']}
packet={'format':'native-c2-same-witness-only-p-replaced-linked-v1','parent_pins':pins,'terms':T,'proof':rows,'endpoint':outrow,'output':put(i(premise,newout)),'definitions':{k:put(v)for k,v in DEFS.items()},'source_pins':{'whole_witness':OP,'full_x0':SP},'source_fields':sourcefields,'witness_binders':[22,23],'changed_fields':['P'],'meaning':'Exact original C2 witness theorem with only literal shallow P7415 replaced by actual P11490 under the same Ex22/Ex23. Every other source field, including literal old U18676, is retained. Not a full canonical C2 theorem or a kernel theorem.'}

def check(c):
 assert c['format']==packet['format']and c['parent_pins']==pins and c['source_pins']=={'whole_witness':OP,'full_x0':SP}
 assert c['source_fields']==sourcefields and c['witness_binders']==[22,23]and c['changed_fields']==['P']
 cm=canon(c['terms']);assert {k:cm[v]for k,v in c['definitions'].items()}==DEFS
 acc=[];imports=0;gens=[];witnesscalls=0
 for j,row in enumerate(c['proof']):
  if row['rule']=='CALL':
   alias=row['parent'];assert alias in('ops','witness');par=ops if alias=='ops'else wp
   if alias=='witness':assert row['export']==name;witnesscalls+=1
   f=apply(par,row['export'],[cm[v]for v in row['args']])
  elif row['rule']=='IMPORT_CHECKED_WHOLE_P':imports+=1;f=i(op,np)
  elif row['rule']=='MP':
   p,qv=row['args'];assert 0<=p<j and 0<=qv<j;a,b=imp(acc[p]);assert a==acc[qv];f=b
  else:
   assert row['rule']=='GEN';x,p=row['args'];assert 0<=p<j and ct[cm[x]][0]=='NUM';f=mk('Q',cm[x],acc[p]);gens.append(ct[cm[x]][1])
  assert f==cm[row['formula']];acc.append(f)
 assert imports==1 and witnesscalls==1 and gens==[23,22]and c['endpoint']==len(acc)-1
 assert acc[c['endpoint']]==cm[c['output']]==i(premise,newout)
 return acc
check(packet)
negative=[]
def bad(label,mutate):
 c=copy.deepcopy(packet);mutate(c)
 try:check(c)
 except(AssertionError,IndexError,KeyError,TypeError,ValueError):negative.append(label)
 else:raise AssertionError(('accepted corruption',label))
bad('unpaid_whole_P',lambda c:next(r for r in c['proof']if r['rule']=='IMPORT_CHECKED_WHOLE_P').__setitem__('rule','HYP'))
bad('forged_whole_P_pin',lambda c:c['parent_pins'].__setitem__('whole_p','0'*64))
bad('forged_witness_pin',lambda c:c['parent_pins'].__setitem__('witness','0'*64))
bad('assumed_canonical_U_definition',lambda c:c['definitions'].__setitem__('RetainedOldU22',c['definitions']['UnprovedCanonicalU13199']))
bad('changed_witness_scope',lambda c:c.__setitem__('witness_binders',[27,28]))
bad('dropped_original_premise',lambda c:c.__setitem__('output',c['definitions']['PReplacedSameWitness']))
for j,row in enumerate(rows):
 if row['rule']=='GEN':bad('wrong_GEN_'+str(j),lambda c,j=j:c['proof'][j]['args'].__setitem__(0,put(num(24))))
mpj=next(j for j,r in enumerate(rows)if r['rule']=='MP');bad('self_MP',lambda c:c['proof'][mpj]['args'].__setitem__(0,mpj))
bad('wrong_last_premise',lambda c:c['proof'][-1]['args'].__setitem__(1,0))
bad('invented_witness_export',lambda c:next(r for r in c['proof']if r.get('parent')=='witness').__setitem__('export','assumed_canonical_C2'))
# Mutate actual conclusions, not merely manifest labels, for forbidden extra changes.
def wrong_out(c,wrong):
 ts=c['terms'];ix={tuple(t):j for j,t in enumerate(ts)}
 @lru_cache(None)
 def ip(j):
  t=ct[j];u=t if t[0]=='NUM'else(t[0],ip(t[1]),ip(t[2]))
  if u not in ix:ix[u]=len(ts);ts.append(list(u))
  return ix[u]
 c['output']=ip(wrong);c['proof'][-1]['formula']=c['output']
wrongbundle=And(D23,And(Well,And(np,And(sm[13199],And(Class,And(Empty,NoApp))))))
wrongU=EX(22,And(D22,EX(23,And(wrongbundle,graphs))))
bad('actual_canonical_U_overclaim',lambda c:wrong_out(c,i(premise,wrongU)))
bad('actual_dropped_graph_fields',lambda c:wrong_out(c,i(premise,EX(22,And(D22,EX(23,newbundle))))))
bad('actual_reversed_result',lambda c:wrong_out(c,i(newout,premise)))
assert len(T)<50000 and len(rows)<50000 and time.monotonic()-TOTALSTART<25
raw=(json.dumps(packet,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
certpath=OWN/'native-c2-same-witness-only-p-replaced-linked-certificate.json'
with certpath.open('xb')as f:f.write(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C2_SAME_WITNESS_ONLY_P_REPLACED_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'generator_sha256':hashlib.sha256(DRIVER.read_bytes()).hexdigest(),'whole_p_independent_reader_sha256':WHOLE_READER_PIN,'alias_reader_sha256':ALIAS_READER_PIN,'parent_pins':pins,'unique_strict_native_parents':len(parentstats),'witness_native_templates':len(done),'inherited_numeric_alias_rows':aliases,'new_alias_rows':0,'rows':len(rows),'terms':len(T),'bytes':len(raw),'source_fields':sourcefields,'original_premise_output':[30834,32259],'literal_P_source_target':[7415,11490],'retained_old_U':18676,'unproved_canonical_U':13199,'witness_binders':[22,23],'changed_occurrences':1,'GEN_rows':[(j,T[r['args'][0]][1])for j,r in enumerate(rows)if r['rule']=='GEN'],'result_free_labels':sorted(fv(i(premise,newout))),'negative_controls':negative,'seconds':time.monotonic()-TOTALSTART,'scope':packet['meaning']}
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with(OWN/'native-c2-same-witness-only-p-replaced-generation.json').open('xb')as f:f.write(raw)
print(json.dumps(report,indent=2))
