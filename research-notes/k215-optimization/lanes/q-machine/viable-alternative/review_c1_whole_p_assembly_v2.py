"""Independent exact C1 whole-P linked proof review; no producer execution."""
from pathlib import Path
import hashlib,json,copy,time
THIS=Path(__file__).resolve();BASE=THIS.parent
prior=BASE/'review_c1_p0_assembly.py';PRIORPIN='801a89a0532f24e769237d28758e8c206685fc4854b8955848e31f3558f6fecb'
assert hashlib.sha256(prior.read_bytes()).hexdigest()==PRIORPIN
exec(compile(prior.read_text(encoding='utf-8-sig').split('assembly(C);negative=[]')[0],str(prior),'exec'),globals())
P0C=C;P0THEOREM=assembly(P0C);P0PIN=CPIN
# Finish the independent literal Well/Subset reconstruction from the prior source reader.
src=(OWN/'review_c1_p_outer_and_guards.py').read_text(encoding='utf-8-sig')
part=src.split('# Independently rebuild old/canonical Well')[1].split('\n',1)[1].split('# Literal finite-parent prefixes')[0]
exec(compile(part,str(OWN/'review_c1_p_outer_and_guards.py'),'exec'),e)
oldfields=e['od']+[e['ow'],e['os'],common];newfields=e['nd']+[e['nw'],e['ns'],np0];aligned=e['final']
assert fv(oldP)==fv(aligned)==fv(canonicalP)=={1,27}
extra={k:(e['spec'][k][1],str((K/e['spec'][k][0]).relative_to(W)))for k in('outer','well','subset')}
for pin,path in extra.values():native(pin,path)
PINS={k:v[0]for k,v in extra.items()};PINS.update(domains='c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089',ops=ops,p0=P0PIN)
assert call(PINS['outer'],'c1WholePBothOuterBinders',())==I(oldP,aligned)
for name,k in(('domain29_toFixed',0),('domain30_toFixed',1)):
 assert call(PINS['domains'],name,())==I(newfields[k],oldfields[k])
assert call(PINS['well'],'c1CanonicalWell29_30ToAlignedOld',())==I(newfields[2],oldfields[2])
assert call(PINS['subset'],'c1CanonicalSubset29_27ToAlignedOld',())==I(newfields[3],oldfields[3])
TARGETPIN='0540d0b66f2590629bba771531cd394f490d1a71f3514239ccfa58d2356c7886'
TARGET=load(E/'native-c1-whole-p-linked-certificate.json',TARGETPIN)
# Derive each binder/implication stage from independently extracted source fields.
o1=I(oldfields[3],common);n1=I(newfields[3],np0)
o2=I(oldfields[2],o1);n2=I(newfields[2],n1)
o3=I(oldfields[1],o2);n3=I(newfields[1],n2)
o4=Q(30,o3);n4=Q(30,n3)
o5=I(oldfields[0],o4);n5=I(newfields[0],n4)
assert Q(29,o5)==aligned and Q(29,n5)==canonicalP
stages={8:I(o1,n1),11:I(o2,n2),14:I(o3,n3),17:I(o4,n4),20:I(o5,n5),23:I(aligned,canonicalP),26:I(oldP,canonicalP)}

def whole(c):
 assert c['format']=='c1-whole-p-forward-linked-v1'and c['parent_pins']==PINS
 assert c['source_pins']==manifest['source']and c['p0_input_manifest_sha256']==MPIN
 assert c['source_terms']=={'original_C1_P':7415,'aligned_C1_P0':9149,'canonical_C1_P':7079,'canonical_C1_P0':7073}
 assert c['whole_capture']=={'Gamma_index':5,'old_bound':29,'fresh_bound':101}
 cm=local(c);d=c['definitions']
 assert set(d)=={'OriginalC1P7415','AlignedOldP29_30','CanonicalC1P7079','old_guard_fields','canonical_guard_fields'}
 assert [cm[d[k]]for k in('OriginalC1P7415','AlignedOldP29_30','CanonicalC1P7079')]==[oldP,aligned,canonicalP]
 assert [cm[k]for k in d['old_guard_fields']]==oldfields and [cm[k]for k in d['canonical_guard_fields']]==newfields
 ds=[];gens=[];imports=0
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   assert set(r)=={'rule','parent','export','args','formula'} and r['parent']in('outer','well','subset','domains','ops')
   f=call(c['parent_pins'][r['parent']],r['export'],tuple(cm[k]for k in r['args']))
  elif r['rule']=='MP':
   assert set(r)=={'rule','args','formula'};a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;p,f=im(ds[a]);assert p==ds[b]
  elif r['rule']=='GEN':
   assert set(r)=={'rule','args','formula'};v,a=r['args'];assert type(a)is int and 0<=a<j and ct[cm[v]][0]=='NUM';f=mk('Q',cm[v],ds[a]);gens.append(ct[cm[v]][1])
  else:
   assert r['rule']=='IMPORT_CHECKED_P0'and set(r)=={'rule','formula'};imports+=1;f=P0THEOREM
  assert f==cm[r['formula']];ds.append(f)
 assert imports==1 and gens==[30,29]and len(ds)==27 and c['endpoint']==26 and ds[-1]==cm[c['output']]==I(oldP,canonicalP)
 for k,f in stages.items():assert ds[k]==f
 return ds[-1]
whole(TARGET);negative=[]

def reject(name,change):
 assert time.monotonic()-START<25;c=copy.deepcopy(TARGET);change(c)
 try:whole(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
 else:raise AssertionError(('accepted_corruption',name))

def put(c,j):
 ix={tuple(t):k for k,t in enumerate(c['terms'])}
 @lru_cache(None)
 def add(v):
  t=ct[v];z=t if t[0]=='NUM'else(t[0],add(t[1]),add(t[2]))
  if z not in ix:ix[z]=len(c['terms']);c['terms'].append(list(z))
  return ix[z]
 return add(j)

def badfinal(c,f):c['output']=put(c,f);c['proof'][-1]['formula']=c['output']
for j in range(1,5):
 p,q=im(local(TARGET)[TARGET['proof'][j]['formula']])
 reject('reversed_guard_'+str(j),lambda c,j=j,p=p,q=q:c['proof'][j].__setitem__('formula',put(c,I(q,p))))
reject('swapped_domain_support',lambda c:c['proof'][1].__setitem__('export','domain30_toFixed'))
reject('guard_direction_in_congruence',lambda c:c['proof'][6]['args'].reverse())
reject('missing_paid_outer',lambda c:c['proof'][25]['args'].__setitem__(1,5))
reject('wrong_GEN30_label',lambda c:c['proof'][15]['args'].__setitem__(0,454))
reject('wrong_GEN29_label',lambda c:c['proof'][21]['args'].__setitem__(0,667))
reject('forward_GEN_reference',lambda c:c['proof'][15]['args'].__setitem__(1,26))
reject('self_MP',lambda c:c['proof'][26]['args'].__setitem__(0,26))
reject('unproved_P0_import',lambda c:c['proof'][5].__setitem__('rule','HYP'))
reject('raw_substitution',lambda c:c['proof'][0].__setitem__('rule','SUBST'))
reject('forged_P0_parent',lambda c:c['parent_pins'].__setitem__('p0','0'*64))
reject('implicit_P0_premise',lambda c:c['proof'][5].__setitem__('args',[0]))
reject('missing_Gamma5_capture',lambda c:c['whole_capture'].__setitem__('fresh_bound',29))
reject('wrong_free_relation',lambda c:badfinal(c,I(safe(oldP,27,28),canonicalP)))
reject('full_C1_overclaim',lambda c:badfinal(c,I(oldP,import_(X,9457))))
reject('direction_reversed',lambda c:badfinal(c,I(canonicalP,oldP)))
reject('false_final_output',lambda c:badfinal(c,F))
bad=copy.deepcopy(P0C);bad['proof'][6]['index']=4
try:assembly(bad)
except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append('actual_P0_Gamma5_corruption')
else:raise AssertionError('corrupt P0 accepted')
assert len(cache)==32 and len(ct)<50000 and time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_COMPLETE_C1_WHOLE_P_PASS','reviewer_sha256':hashlib.sha256(THIS.read_bytes()).hexdigest(),'certificate_sha256':TARGETPIN,'P0_certificate_sha256':P0PIN,'P0_reviewer_sha256':PRIORPIN,'native_reader_sha256':RP,'source_witness':OP,'source_X0':XP,'source_fields_old':[8128,8341,23215,8733,9149],'source_fields_canonical':[723,728,3209,6112,7073],'outer_source':AP,'guard_directions':'canonical to old for D29,D30,Well,Subset; old to canonical P0','closed_GEN_labels':[30,29],'free_labels':[1,27],'whole_capture':[29,101],'capture_clause':5,'native_parent_count':len(cache),'native_parents':parentstats,'child_link_rows':sum(x.get('link_rows',0)for x in childstats),'P0_assembly_rows':102,'new_whole_P_rows':27,'source_review_conditions':[],'required_corrections':[],'negative_controls':negative,'syntax_terms':len(ct),'seconds':time.monotonic()-START,'scope':'Exact C1 supplied P7415 implies canonical P7079 at the same free witness27, consuming paid outer alpha, four contravariant guards and all eleven real finite P0 proofs. No full C1/U/X0, uniform numerical bound or Lean/kernel claim.'}
with(OWN/'c1-whole-p-assembly-independent-check.json').open('xb')as f:f.write((json.dumps(report,indent=2)+'\n').encode())
print(json.dumps({k:v for k,v in report.items()if k!='native_parents'},indent=2))
