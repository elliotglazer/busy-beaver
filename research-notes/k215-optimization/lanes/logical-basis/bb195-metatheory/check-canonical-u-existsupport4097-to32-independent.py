"""Independent selected support existential4097-to32 audit."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
H=Path(__file__).resolve().parent;W=H.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';START=time.monotonic()
p=H/'check-canonical-u-exist26-to31-independent.py';SR='0715193508b3886ba919844c5afb326f404ebe6428129d094305fbc606329437';assert hashlib.sha256(p.read_bytes()).hexdigest()==SR
text=p.read_text(encoding='utf-8-sig');assert text.count('\nPINS=')==1;e={'__file__':str(p)};exec(compile(text.split('\nPINS=')[0],str(p),'exec'),e)
ts=e['ts'];mk=e['mk'];N=e['N'];I=e['I'];Q=e['Q'];F=e['F'];imp=e['imp'];both=e['both'];ad=e['ad'];ex=e['ex'];fv=e['fv'];labs=e['labs'];it=e['it'];local=e['local'];sub=e['sub'];load=e['load'];unsafe=e['unsafe']
W0=e['W1'];dr,tail=ad(W0,29);ds,tail=ad(tail,30);well,tail=imp(tail);ps,outer0=imp(tail);dg,oldex=both(ex(outer0,31));q4097,ff=imp(oldex);assert ff==F and ts[q4097][:2]==('Q',N(4097));A=ts[q4097][2]
SP='234f572a69a89c2bd389bbc6c64834cfdd6dfbc5119cb3b8098a46778118a1f5';sp=load(E/'native-canonical-u-exist26-to31-linked-certificate.json',SP);assert it(sp,sp['definitions']['OutputWholeU'])==W0
counter=e['e']['e']['captures'];before=Counter(counter);B=sub(A,4097,32);assert Counter(counter)==before
AND=lambda a,b:I(I(a,I(b,F)),F);EX=lambda z,a:I(Q(z,I(a,F)),F)
newex=I(Q(32,B),F);outer1=EX(31,AND(dg,newex));wrap=lambda v:Q(29,I(dr,Q(30,I(ds,I(well,I(ps,v))))));W1=wrap(outer1)
assert outer0==EX(31,AND(dg,oldex))and W0==wrap(outer0)
assert fv(A)=={1,27,29,31,4097}and fv(B)=={1,27,29,31,32}and fv(W0)==fv(W1)=={1,27}
@lru_cache(None)
def uniform(j,x,y):
 t=ts[j]
 if t[0]=='NUM':return N(y)if t[1]==x else j
 return mk(t[0],uniform(t[1],x,y),uniform(t[2],x,y))
@lru_cache(None)
def count_binders(j,z):
 t=ts[j]
 if t[0]in('NUM','R'):return 0
 if t[0]=='I':return count_binders(t[1],z)+count_binders(t[2],z)
 assert t[0]=='Q';return (ts[t[1]]==('NUM',z))+count_binders(t[2],z)
assert count_binders(A,4097)==count_binders(B,4097)==2
assert count_binders(W0,4097)==4 and count_binders(W1,4097)==3
assert uniform(A,4097,32)!=B and W1!=uniform(W0,4097,32)and W1!=sub(W0,4097,32)
assert 4097 in labs(ps)and 4097 not in fv(ps)
PINS={'transport':'b615f55e2e932e23e2e19fac656129e572ae13c1ca5e98d354b74492f07441d6','target':'91d6aec1465a5f13c2c68340d722a4cf059b8cdd42bbdb27b4e646dc2e1c1b12','source':'d5f13835cac7e34b473e957f9bef68557ff1067f1037d03974c21c35c71125b9','ops':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}
paths={k:E/('native-canonical-u-existsupport4097-to32-'+k+'-certificate.json')for k in('transport','target','source')};paths['ops']=K/'native-neighborhood-probe-change-certificate.json';parents={k:load(paths[k],pin)for k,pin in PINS.items()}
LP='ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7';C=load(E/'native-canonical-u-existsupport4097-to32-linked-certificate.json',LP)
EQ=mk('E',N(4097),N(32));expected={'transport':I(EQ,I(B,A)),'target':I(A,Q(32,A)),'source':I(B,Q(4097,B))}
exports={'transport':'canonicalExist4097To32ReverseTransport','target':'canonicalExist4097To32OriginalBodyVacuity','source':'canonicalExist4097To32RenamedBodyVacuity'}
pdefs={'OriginalNegatedPayload':A,'RenamedNegatedPayload':B,'OldExist4097':oldex,'NewExist32':newex,'InputWholeU':W0,'OutputWholeU':W1,'DrowUnchanged':dr,'DsupportUnchanged':ds,'InputWellUnchanged':well,'InputPSUnchanged':ps,'GraphDomainUnchanged':dg,'OuterExist31Before':outer0,'OuterExist31After':outer1}
defs={'InputWholeU':W0,'OutputWholeU':W1,'OriginalNegatedPayload':A,'RenamedNegatedPayload':B,'OldExist4097':oldex,'NewExist32':newex,'UnchangedDrow':dr,'UnchangedDsupport':ds,'UnchangedInputWell':well,'UnchangedInputPS':ps,'GraphDomainUnchanged':dg,'OuterExist31Before':outer0,'OuterExist31After':outer1}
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
tr=parents['transport'];assert any(r['rule']=='SYM'and[it(tr,v)for v in r['args']]==[N(4097),N(32)]for r in tr['templates'][-1]['proof'])
def call(alias,name,args):
 s=done[alias][name];assert not s['guards']and len(args)==len(s['parameters']);binding=tuple(zip(s['parameters'],args))
 for a,b in s['disequalities']:
  a,b=ts[it(parents[alias],a,binding)],ts[it(parents[alias],b,binding)];assert a[0]==b[0]=='NUM'and a[1]!=b[1]
 return it(parents[alias],s['output'],binding)
allowed={('transport',exports['transport']),('target',exports['target']),('source',exports['source'])}|{('ops',n)for n in('exchange','nativeSpecializationQuantifiedInputs','nativeAlphaLiftQuantifiedInputs','composition','k','nativeS','distribution')}
def check(c):
 assert c['format']=='exact-canonical-u-existsupport4097-to32-linked-v1'and c['parent_pins']==PINS and c['graph_alpha_source_sha256']==SP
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
 assert len(out)==54 and c['endpoint']==53 and out[-1]==cm[c['output']]==I(W0,W1)
 assert gens==[(3,32),(5,32),(10,32),(11,4097),(27,31),(44,30),(51,29)]
 assert out[0]==expected['transport']and out[4]==expected['target']and out[9]==expected['source']
 assert out[8]==I(Q(32,B),A)and out[14]==I(Q(32,B),Q(4097,A))and out[16]==I(oldex,newex)and out[24]==I(AND(dg,oldex),AND(dg,newex))and out[31]==I(outer0,outer1)
 assert calls[6]==(15,'ops','composition',(Q(32,B),Q(4097,A),F))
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
reject('changed shadowed4097 binders',lambda c:wrong(c,I(W0,wrap(EX(31,AND(dg,I(Q(32,uniform(A,4097,32)),F)))))))
reject('whole free substitution instead of bound alpha',lambda c:wrong(c,I(W0,sub(W0,4097,32))))
reject('removed graph domain',lambda c:c['definitions'].__setitem__('GraphDomainUnchanged',put(c,F)))
reject('skipped graph existential',lambda c:wrong(c,I(W0,wrap(newex))))
reject('wrong input PS',lambda c:c['definitions'].__setitem__('UnchangedInputPS',put(c,F)))
reject('literal C1 U overclaim',lambda c:wrong(c,I(W0,it(e['e']['e']['X'],9325))))
reject('unconditional whole U',lambda c:wrong(c,W1))
reject('only local existential claimed as full lift',lambda c:wrong(c,I(oldex,newex)))
reject('reversed Q-alpha',lambda c:c['proof'][14].__setitem__('formula',put(c,I(Q(4097,A),Q(32,B)))))
reject('wrong contraposition order',lambda c:c['proof'][15]['args'].__setitem__(0,put(c,Q(4097,A))))
reject('changed graph-domain conjunction',lambda c:c['proof'][19]['args'].__setitem__(1,put(c,F)))
reject('wrong primitive E orientation',lambda c:c['proof'][1]['args'].__setitem__(0,put(c,mk('E',N(32),N(4097)))))
reject('forged source pin',lambda c:c.__setitem__('graph_alpha_source_sha256','0'*64))
reject('open hypothesis',lambda c:c['proof'][0].__setitem__('rule','HYP'))
reject('missing target vacuity',lambda c:c['proof'][8]['args'].__setitem__(1,3))
reject('self MP',lambda c:c['proof'][13]['args'].__setitem__(0,13))
for j in(3,5,10,11,27,44,51):reject('wrong GEN '+str(j),lambda c,j=j:c['proof'][j]['args'].__setitem__(0,put(c,N(27))))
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
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_CANONICAL_U_EXIST_SUPPORT4097_TO32_PASS','certificate_sha256':LP,'reader_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_only_reader_sha256':SR,'graph_formula_source_sha256':SP,'native_parents':stats,'new_capture_events':[],'unchanged_inner4097_count':2,'whole4097_counts':[4,3],'source_body_FV':sorted(fv(A)),'target_body_FV':sorted(fv(B)),'whole_FV':[1,27],'root_rows':{k:len(parents[k]['templates'][-1]['proof'])for k in exports},'root_guards':{k:len(parents[k]['templates'][-1]['disequalities'])for k in exports},'linked_rows':54,'GEN_rows':[[3,32],[5,32],[10,32],[11,4097],[27,31],[44,30],[51,29]],'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Closed exact selected support Ex4097-to32 comparison, reverse universal-alpha and contraposition with graph-domain/conjunction and Ex31 lifts. Two inner4097 binders remain literal. No unconditional U, full C1 U or X0/kernel claim.'}
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576;(H/'canonical-u-existsupport4097-to32-independent-check.json').write_bytes(raw);print(raw.decode())

