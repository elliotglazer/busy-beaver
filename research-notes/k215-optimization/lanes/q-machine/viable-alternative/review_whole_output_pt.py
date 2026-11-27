"""Independent whole output-PT review, consuming actual finite dependencies."""
from pathlib import Path
import hashlib,json,copy,time
THIS=Path(__file__).resolve();H=THIS.parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative'
P0READER='032a51101582bcd7b5373006d77b5cd699dc72ed6a6b12d7383b5bd39909960f'
p=K/'review_forward_output_pt_p0_assembly.py';assert hashlib.sha256(p.read_bytes()).hexdigest()==P0READER
exec(compile(p.read_text(encoding='utf-8-sig').split('\nnegative=[]')[0],str(p),'exec'),globals())
P0C=C;P0PIN=CPIN;P0THEOREM=assembly(P0C)
# Recover raw and paid output occurrences independently of target metadata.
_,rawPT=uparts(oldU,[40,41,42,43]);assert rawPT==import_(O,7457)and p0part(rawPT,[17,20])==op0
LP='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535'
L=load(H/'native-old-u-four-outer-linked-certificate.json',LP)
_,paidU=im(import_(L,L['output']));assert paidU==import_(L,L['definitions']['OuterAlignedOldU'])
_,oldPT=uparts(paidU,[24,25,26,27]);assert oldPT==import_(L,1214)==import_(L,L['definitions']['AlignedOldPT'])==safe(rawPT,42,26)and oldPT!=rawPT
assert ct[oldPT][:2]==('Q',Num(17))
first=Q(28,safe(ct[oldPT][2],17,28));d,inner=allguard(first,28);assert ct[inner][:2]==('Q',Num(20))
aligned=Q(28,I(d,Q(29,safe(ct[inner][2],20,29))))

def fields(j):
 ds=[]
 for v in(28,29):d,j=allguard(j,v);ds.append(d)
 w,j=im(j);s,p0=im(j);return ds+[w,s,p0]
of=fields(aligned);nf=fields(actualPT)
assert of[4]==common and nf[4]==np0 and nf[:2]==[import_(X,k)for k in(594,723)]
assert nf[2]==import_(X,10037)and nf[3]==import_(X,12423)
assert fv(oldPT)==fv(first)==fv(aligned)==fv(actualPT)=={1,26}and fv(of[3])==fv(nf[3])=={1,26,28}
assert fv(common)==fv(np0)=={1,28}and ct[olds[5]][:2]==('Q',Num(101))
AP='72a0ad10d9fc071108a945d18a0e263f789617e6b1d53d1a391e9c40a1b4ae4a'
PACK=load(M/'native-u-output-pt-alpha-guard-packet.json',AP)
EXTRA={'outer':('0da303a9933526844833394b19cc7d927b6d8f488cfb1b7cb0272a143c6c3437','native-u-output-pt-outer-supplier-certificate.json'),'subset':('44f760859f0c894c5ea0b0e68a16a883b2e9953bfe2eba894d75b6b892cdba30','native-u-output-pt-subset-supplier-certificate.json'),'well':('f37aa694ff784cbae4f4fc118449f7c4b98da8e9f2d873d5e7dc82d9d9399b61','native-u-output-pt-well-supplier-certificate.json')}
for pin,name in EXTRA.values():native(pin,str((M/name).relative_to(W)))
PINS={k:v[0]for k,v in EXTRA.items()};PINS.update(domains='c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089',ops=ops,p0=P0PIN)
assert PACK['parent_pins']=={k:v for k,v in PINS.items()if k not in('p0','ops')}
expecteddefs={'ExactUAlignedOldPT1214':oldPT,'MatrixAlignedOldPT28_29':aligned,'ActualPT13164':actualPT,'old_guard_fields':of,'actual_guard_fields':nf}
pc=local(PACK)
assert {k:[pc[j]for j in v]if isinstance(v,list)else pc[v]for k,v in PACK['definitions'].items()}==expecteddefs
assert PACK['pending_P0_interface']['proof_export']is None
wanted={'paid_outer_forward':I(oldPT,aligned),'domain28_reverse':I(nf[0],of[0]),'domain29_reverse':I(nf[1],of[1]),'well_reverse':I(nf[2],of[2]),'subset_reverse':I(nf[3],of[3])}
for name,idx in PACK['exports'].items():
 r=PACK['proof'][idx];assert r['rule']=='CALL'and not r['args']
 assert call(PINS[r['parent']],r['export'],())==pc[r['formula']]==wanted[name]
assert set(PACK['exports'])==set(wanted)
REVIEWPIN='8c4dca455f817f507f6030e5dee5181eac976a63ba73c1ba2598ce967869da6e'
assert hashlib.sha256((K/'forward-output-pt-p0-assembly-independent-review.txt').read_bytes()).hexdigest()==REVIEWPIN
assert hashlib.sha256((K/'u-output-pt-alpha-guard-independent-review.txt').read_bytes()).hexdigest()=='830813351928dfc3cbbc8a7b45982bc919839093a6bd7f4d0721d4e9408bea0e'
TARGETPIN='9f1a275a73b141c436b0269c60418820e15c701c941097e72d4b3cbc5cf4d6ac'
TARGET=load(M/'native-u-output-pt-whole-p-forward-linked-certificate.json',TARGETPIN)
o1=I(of[3],common);n1=I(nf[3],np0);o2=I(of[2],o1);n2=I(nf[2],n1);o3=I(of[1],o2);n3=I(nf[1],n2);o4=Q(29,o3);n4=Q(29,n3);o5=I(of[0],o4);n5=I(nf[0],n4)
assert Q(28,o5)==aligned and Q(28,n5)==actualPT
stages={4:I(o1,n1),8:I(o2,n2),12:I(o3,n3),15:I(o4,n4),19:I(o5,n5),22:I(aligned,actualPT),23:I(oldPT,aligned),26:I(oldPT,actualPT)}

def whole(c):
 assert c['format']=='forward-output-pt-whole-p-linked-v1'and c['parent_pins']==PINS
 assert c['source_pins']=={'whole_witness':OP,'full_x0':XP,'paid_outer_U':LP,'alpha_guard_packet':AP}
 assert c['source_terms']=={'actual_PT':13164,'actual_P0':13158,'paid_U_old_PT':1214,'raw_old_PT':7457,'old_P0':7385}
 assert c['P0_checker_sha256']==P0READER and c['P0_independent_review_sha256']==REVIEWPIN
 cm=local(c);d=c['definitions'];defs={'ActualPT13164':actualPT,'MatrixAlignedOldPT28_29':aligned,'ExactUAlignedOldPT1214':oldPT,'RawOldPT7457At42':rawPT,'ActualP0_13158':np0,'OldWholeCaptureSafeP0':common,'old_guard_fields':of,'actual_guard_fields':nf}
 assert {k:[cm[v]for v in val]if isinstance(val,list)else cm[val]for k,val in d.items()}==defs
 ds=[];gens=[];imports=0
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   assert set(r)=={'rule','parent','export','args','formula'}and r['parent']in('outer','subset','well','domains','ops');f=call(c['parent_pins'][r['parent']],r['export'],tuple(cm[v]for v in r['args']))
  elif r['rule']=='MP':
   assert set(r)=={'rule','args','formula'};a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;p,f=im(ds[a]);assert p==ds[b]
  elif r['rule']=='GEN':
   assert set(r)=={'rule','args','formula'};v,a=r['args'];assert type(a)is int and 0<=a<j and ct[cm[v]][0]=='NUM';f=mk('Q',cm[v],ds[a]);gens.append(ct[cm[v]][1])
  else:assert r['rule']=='IMPORT_CHECKED_PT_P0'and set(r)=={'rule','formula'};f=P0THEOREM;imports+=1
  assert f==cm[r['formula']];ds.append(f)
 assert imports==1 and gens==[29,28]and len(ds)==27 and c['endpoint']==26 and ds[-1]==cm[c['output']]==I(oldPT,actualPT)
 for j,f in stages.items():assert ds[j]==f
 return ds[-1]
whole(TARGET);negative=[]

def put(c,j):
 ix={tuple(t):k for k,t in enumerate(c['terms'])}
 @lru_cache(None)
 def add(v):
  t=ct[v];z=t if t[0]=='NUM'else(t[0],add(t[1]),add(t[2]))
  if z not in ix:ix[z]=len(c['terms']);c['terms'].append(list(z))
  return ix[z]
 return add(j)

def reject(name,edit):
 assert time.monotonic()-START<25;c=copy.deepcopy(TARGET);edit(c)
 try:whole(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('accepted corruption',name))

def wrong(c,f):c['output']=put(c,f);c['proof'][-1]['formula']=c['output']
for j in(1,5,9,16):
 a,b=im(local(TARGET)[TARGET['proof'][j]['formula']]);reject('reversed_guard_'+str(j),lambda c,j=j,a=a,b=b:c['proof'][j].__setitem__('formula',put(c,I(b,a))))
reject('wrong_domain28_probe',lambda c:c['proof'][16].__setitem__('export','domain27_toFixed'))
reject('GEN29_binds28',lambda c:c['proof'][13]['args'].__setitem__(0,197))
reject('GEN28_binds29',lambda c:c['proof'][20]['args'].__setitem__(0,430))
reject('forward_GEN_reference',lambda c:c['proof'][13]['args'].__setitem__(1,26))
reject('self_MP',lambda c:c['proof'][26]['args'].__setitem__(0,26))
reject('missing_outer_proof',lambda c:c['proof'][25]['args'].__setitem__(1,0))
reject('unproved_P0_import',lambda c:c['proof'][0].__setitem__('rule','HYP'))
reject('P0_import_hypothesis_added',lambda c:c['proof'][0].__setitem__('args',[0]))
reject('forged_P0_pin',lambda c:c['parent_pins'].__setitem__('p0','0'*64))
reject('raw_substitution',lambda c:c['proof'][23].__setitem__('rule','SUBST'))
reject('raw42_input',lambda c:wrong(c,I(rawPT,actualPT)))
reject('input_PS_output',lambda c:wrong(c,I(oldPT,actualPS)))
reject('shallow_P_output',lambda c:wrong(c,I(oldPT,import_(X,11490))))
reject('whole_U_overclaim',lambda c:wrong(c,I(oldU,actualU)))
reject('reversed_endpoint',lambda c:wrong(c,I(actualPT,oldPT)))
reject('dropped_input',lambda c:wrong(c,actualPT))
reject('wrong_free_witness',lambda c:wrong(c,I(safe(oldPT,26,27),actualPT)))
bad=copy.deepcopy(P0C);bad['proof'][6]['index']=4
try:assembly(bad)
except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append('actual_P0_Gamma5_corruption')
else:raise AssertionError('corrupt P0 accepted')
assert len(cache)==31 and len(ct)<50000 and time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_WHOLE_OUTPUT_PT_PASS','certificate_sha256':TARGETPIN,'reviewer_sha256':hashlib.sha256(THIS.read_bytes()).hexdigest(),'P0_certificate_sha256':P0PIN,'P0_reader_sha256':P0READER,'P0_review_sha256':REVIEWPIN,'native_reader_sha256':RP,'paid_outer_U_sha256':LP,'alpha_guard_packet_sha256':AP,'source_X0':XP,'source_witness':OP,'source_terms':{'raw_old_PT':7457,'paid_old_PT':1214,'actual_PT':13164,'actual_P0':13158},'free_labels':[1,26],'principal_alpha':[17,28,20,29],'whole_matrix_substitution':[17,28],'capture':[28,101],'capture_clause':5,'guard_directions':'actual to old D28,D29,Well10037,Subset12423; old to actual P0','closed_GEN_labels':[29,28],'native_parent_count':len(cache),'native_parents':parentstats,'P0_child_link_rows':sum(x.get('link_rows',0)for x in childstats),'P0_assembly_rows':102,'new_rows':27,'source_review_conditions':[],'required_corrections':[],'negative_controls':negative,'seconds':time.monotonic()-START,'syntax_terms':len(ct),'scope':'Exact closed finite paid-oldPT1214 implies actualPT13164 at the same free26. All real matrix and guard/alpha dependencies replayed. No whole U/C2/X0, numerical totality or Lean/MM0 kernel claim.'}
with(H/'whole-output-pt-independent-check.json').open('xb')as f:f.write((json.dumps(report,indent=2)+'\n').encode())
print(json.dumps({k:v for k,v in report.items()if k!='native_parents'},indent=2))
