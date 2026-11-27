"""Independent exact source/native audit of canonical existential26-to31."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';START=time.monotonic()
p=H/'check-canonical-u-first-alpha24-to29-independent.py';SR='a9ad7d3ba61218ad9e511dd309eb5830f71431adea5322e2b6b109878fff6412';assert hashlib.sha256(p.read_bytes()).hexdigest()==SR
text=p.read_text(encoding='utf-8-sig');assert text.count('\nPINS=')==1;e={'__file__':str(p)};exec(compile(text.split('\nPINS=')[0],str(p),'exec'),e)
ts=e['ts'];mk=e['mk'];N=e['N'];I=e['I'];Q=e['Q'];F=e['F'];imp=e['imp'];both=e['both'];ad=e['ad'];ex=e['ex'];fv=e['fv'];labs=e['labs'];it=e['it'];local=e['local'];sub=e['sub'];load=e['load'];unsafe=e['unsafe']
first=e['V'];dr,q25=imp(ts[first][2]);assert ts[first][:2]==('Q',N(29))and ts[q25][:2]==('Q',N(25))
before=Counter(e['e']['captures']);body30=sub(ts[q25][2],25,30);assert Counter(e['e']['captures'])==before
W0=Q(29,I(dr,Q(30,body30)));ds,tail=imp(body30);well,tail=imp(tail);ps,oldex=imp(tail)
SP='a653e27d06afca389297f96bb0c46c82e137c77011590fc69530612f8c4a0b39';sp=load(E/'native-canonical-u-support25-to30-linked-certificate.json',SP)
assert it(sp,sp['definitions']['InputWholeU'])==first and it(sp,sp['definitions']['OutputWholeU'])==W0
q26,ff=imp(oldex);assert ff==F and ts[q26][:2]==('Q',N(26));A=ts[q26][2];payload,ff=imp(A);assert ff==F
B=sub(A,26,31);added=Counter(e['e']['captures'])-before;assert len(added)==1 and sum(added.values())==1 and all(k[1:]==(26,31,31,4097)for k in added)
assert sub(B,31,26)!=A
newex=I(Q(31,B),F);wrap=lambda v:Q(29,I(dr,Q(30,I(ds,I(well,I(ps,v))))));W1=wrap(newex)
assert W0==wrap(oldex) and fv(A)=={1,26,27,29}and fv(B)=={1,27,29,31}and fv(W0)==fv(W1)=={1,27}
assert W1!=sub(W0,26,31) # free substitution cannot rename a bound graph variable
assert newex!=I(Q(31,unsafe(A,26,31)),F)
# The entire source input PS and its separately bound26 stay literal.
assert 26 in labs(ps)and 26 not in fv(ps);d31,support=both(ex(newex,31));d4097,remaining=both(ex(support,4097))
d26,old_support=both(ex(oldex,26));old_d4097,old_remaining=both(ex(old_support,4097));assert d4097==old_d4097
PINS={'transport':'40d8cd97e4c7b5ecd02ecda15a55a95d48bc31f7bd30a3b27dc176618cab916c','target':'23db739f31a1683ab3715ec5097cd95ea592fbb428ed445ba39e0cbba11d2be3','source':'f103510308f3db18f39440adaf65f5195ef6ca87dab3dcc8a58fd68edc587898','ops':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}
paths={k:E/('native-canonical-u-exist26-to31-'+k+'-certificate.json')for k in('transport','target','source')};paths['ops']=K/'native-neighborhood-probe-change-certificate.json';parents={k:load(paths[k],pin)for k,pin in PINS.items()}
LP='234f572a69a89c2bd389bbc6c64834cfdd6dfbc5119cb3b8098a46778118a1f5';C=load(E/'native-canonical-u-exist26-to31-linked-certificate.json',LP)
EQ=mk('E',N(26),N(31));expected={'transport':I(EQ,I(B,A)),'target':I(A,Q(31,A)),'source':I(B,Q(26,B))}
exports={'transport':'canonicalExist26To31ReverseTransport','target':'canonicalExist26To31OriginalBodyVacuity','source':'canonicalExist26To31RenamedBodyVacuity'}
pdefs={'OriginalNegatedPayload':A,'RenamedNegatedPayload':B,'OldExist26':oldex,'NewExist31':newex,'InputWholeU':W0,'OutputWholeU':W1,'DrowUnchanged':dr,'DsupportUnchanged':ds,'InputWellUnchanged':well,'InputPSUnchanged':ps}
defs={'InputWholeU':W0,'OutputWholeU':W1,'OriginalNegatedPayload':A,'RenamedNegatedPayload':B,'OldExist26':oldex,'NewExist31':newex,'UnchangedDrow':dr,'UnchangedDsupport':ds,'UnchangedInputWell':well,'UnchangedInputPS':ps}
reader=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP
body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
env={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),env);replay=env['ns']['replay'];done={};stats={}
for key,c in parents.items():
 assert time.monotonic()-START<25
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 if key!='ops':
  assert c['parent_certificate_sha256']==PINS['ops']and c['specialization_source_pin']==SP and len(c['templates'])==98
  assert c['templates'][:97]==parents['ops']['templates']and c['terms'][:len(parents['ops']['terms'])]==parents['ops']['terms']
  assert c['roots']==[exports[key]]and set(c['definitions'])==set(pdefs)and{k:it(c,v)for k,v in c['definitions'].items()}==pdefs
  r=c['templates'][-1];assert not r['parameters']and not r['guards']and it(c,r['output'])==expected[key]
  assert all(c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]for a,b in r['disequalities'])
 d,sz,dep,cnt=replay(c);assert not cnt.get('CODE_ALIAS_R00',0);done[key]=d;stats[key]={'sha256':PINS[key],'templates':len(d),'rows':sum(len(t['proof'])for t in c['templates'])}
tr=parents['transport'];assert any(r['rule']=='SYM'and[it(tr,v)for v in r['args']]==[N(26),N(31)]for r in tr['templates'][-1]['proof'])
def call(alias,name,args):
 s=done[alias][name];assert not s['guards']and len(args)==len(s['parameters']);binding=tuple(zip(s['parameters'],args))
 for a,b in s['disequalities']:
  a,b=ts[it(parents[alias],a,binding)],ts[it(parents[alias],b,binding)];assert a[0]==b[0]=='NUM'and a[1]!=b[1]
 return it(parents[alias],s['output'],binding)
allowed={('transport',exports['transport']),('target',exports['target']),('source',exports['source'])}|{('ops',n)for n in('exchange','nativeSpecializationQuantifiedInputs','nativeAlphaLiftQuantifiedInputs','composition','k','nativeS','distribution')}
def check(c):
 assert c['format']=='exact-canonical-u-exist26-to31-linked-v1'and c['parent_pins']==PINS and c['support_alpha_source_sha256']==SP
 cm=local(c);assert set(c['definitions'])==set(defs)and{k:cm[v]for k,v in c['definitions'].items()}==defs
 out=[];gens=[];calls=[]
 for j,r in enumerate(c['proof']):
  if r['rule']=='CALL':
   assert(r['parent'],r['export'])in allowed;args=tuple(cm[v]for v in r['args']);f=call(r['parent'],r['export'],args);calls.append((j,r['parent'],r['export'],args))
  elif r['rule']=='MP':
   a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;p,f=imp(out[a]);assert p==out[b]
  else:
   assert r['rule']=='GEN';v,a=r['args'];assert type(a)is int and 0<=a<j and ts[cm[v]][0]=='NUM';f=mk('Q',cm[v],out[a]);gens.append((j,ts[cm[v]][1]))
  assert f==cm[r['formula']];out.append(f)
 assert len(out)==39 and c['endpoint']==38 and out[-1]==cm[c['output']]==I(W0,W1)
 assert gens==[(3,31),(5,31),(10,31),(11,26),(29,30),(36,29)]
 assert out[0]==expected['transport']and out[4]==expected['target']and out[9]==expected['source']
 assert out[8]==I(Q(31,B),A)and out[14]==I(Q(31,B),Q(26,A))and out[16]==I(oldex,newex)
 assert calls[6]==(15,'ops','composition',(Q(31,B),Q(26,A),F))
 return out
out=check(C)
negative=[]
def put(c,j):
 tt=c['terms'];idx={tuple(t):k for k,t in enumerate(tt)}
 @lru_cache(None)
 def go(v):
  t=ts[v];z=t if t[0]=='NUM'else(t[0],go(t[1]),go(t[2]))
  if z not in idx:idx[z]=len(tt);tt.append(list(z))
  return idx[z]
 return go(j)
def wrong(c,j):c['output']=put(c,j);c['proof'][-1]['formula']=c['output']
def reject(name,edit):
 assert time.monotonic()-START<25
 c=copy.deepcopy(C);edit(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(name)
 else:raise AssertionError(('corruption accepted',name))
reject('unsafe captured output',lambda c:wrong(c,I(W0,wrap(I(Q(31,unsafe(A,26,31)),F)))))
reject('whole free substitution instead of bound alpha',lambda c:wrong(c,I(W0,sub(W0,26,31))))
reject('wrong input PS',lambda c:c['definitions'].__setitem__('UnchangedInputPS',put(c,F)))
reject('literal C1 U overclaim',lambda c:wrong(c,I(W0,it(e['e']['X'],9325))))
reject('unconditional whole U',lambda c:wrong(c,W1))
reject('only local existential claimed as full lift',lambda c:wrong(c,I(oldex,newex)))
reject('reversed Q-alpha',lambda c:c['proof'][14].__setitem__('formula',put(c,I(Q(26,A),Q(31,B)))))
reject('wrong contraposition order',lambda c:c['proof'][15]['args'].__setitem__(0,put(c,Q(26,A))))
reject('false inverse substitution',lambda c:c['proof'][6]['args'].__setitem__(3,put(c,sub(B,31,26))))
reject('wrong primitive E orientation',lambda c:c['proof'][1]['args'].__setitem__(0,put(c,mk('E',N(31),N(26)))))
reject('forged source pin',lambda c:c.__setitem__('support_alpha_source_sha256','0'*64))
reject('open hypothesis',lambda c:c['proof'][0].__setitem__('rule','HYP'))
reject('missing target vacuity',lambda c:c['proof'][8]['args'].__setitem__(1,3))
reject('self MP',lambda c:c['proof'][13]['args'].__setitem__(0,13))
for j in(3,5,10,11,29,36):reject('wrong GEN '+str(j),lambda c,j=j:c['proof'][j]['args'].__setitem__(0,put(c,N(27))))
for key in('transport','target','source'):
 for mode in('guard_first','guard_middle','guard_last','HYP','self_MP','wrong_output'):
  assert time.monotonic()-START<25
  bad=copy.deepcopy(parents[key]);r=bad['templates'][-1]
  if mode.startswith('guard_'):r['disequalities'].pop({'guard_first':0,'guard_middle':len(r['disequalities'])//2,'guard_last':len(r['disequalities'])-1}[mode])
  elif mode=='HYP':r['proof'][0]['rule']='HYP'
  elif mode=='self_MP':
   j=next(j for j,q in enumerate(r['proof'])if q['rule']=='MP');r['proof'][j]['args'][0]=j
  else:r['output']=bad['definitions']['OutputWholeU']
  try:replay(bad)
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(key+':'+mode)
  else:raise AssertionError(('bad native parent accepted',key,mode))
assert time.monotonic()-START<25
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_CANONICAL_U_EXIST26_TO31_PASS','certificate_sha256':LP,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_only_reader_sha256':SR,'support_formula_source_sha256':SP,'native_parents':stats,'new_capture':[31,4097],'prior_existential_support_preserved':4097,'inverse_substitution_identity':False,'source_body_FV':sorted(fv(A)),'target_body_FV':sorted(fv(B)),'whole_FV':[1,27],'root_rows':{k:len(parents[k]['templates'][-1]['proof'])for k in exports},'root_guards':{k:len(parents[k]['templates'][-1]['disequalities'])for k in exports},'linked_rows':39,'GEN_rows':[[3,31],[5,31],[10,31],[11,26],[29,30],[36,29]],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Closed exact InputWholeU->OutputWholeU, paying graph Ex26-to31 by reverse universal-alpha and native composition to falsity. Surrounding input fields/support4097 unchanged. No assumption that either wholeU is a theorem, no full C1 U or X0/kernel result.'}
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576;(H/'canonical-u-exist26-to31-independent-check.json').write_bytes(raw);print(raw.decode())

