"""Exact final C2-U assembly; emission gated on independently accepted whole PT."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import hashlib,json,copy,time
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';QDIR=W/'lanes/q-machine/viable-alternative';E=W/'lanes/equality-seed/full-q-n-calculus'
# Replaced only when the exact produced whole-PT proof and its distinct review arrive.
PTFILE='lanes/logical-basis/bb195-metatheory/native-u-output-pt-whole-p-forward-linked-certificate.json';PTPIN='9f1a275a73b141c436b0269c60418820e15c701c941097e72d4b3cbc5cf4d6ac';PTREVIEW='lanes/q-machine/viable-alternative/whole-output-pt-independent-review.txt';PTREVIEWPIN='6fd66954222e92d09e48a72cedd2e277894823a2dd64d90a9bf39c4de32c5bcc'
if not all(isinstance(x,str) and x for x in(PTFILE,PTPIN,PTREVIEW,PTREVIEWPIN)):
 print('AWAITING_EXACT_WHOLE_PT_CERTIFICATE_AND_DISTINCT_INDEPENDENT_REVIEW');raise SystemExit(0)
assert len(PTPIN)==len(PTREVIEWPIN)==64
assert hashlib.sha256((W/PTREVIEW).read_bytes()).hexdigest()==PTREVIEWPIN
START=time.monotonic()
def prefix(path,pin,marker):
 raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;txt=raw.decode('utf-8-sig');assert txt.count(marker)==1;e={'__file__':str(path)};exec(compile(txt.split(marker)[0],str(path),'exec'),e);return e
# Recover every exact source field, without writes or proof assumptions.
e=prefix(H/'build_u_whole_assembly_intake.py','ce686a3e1a3d846b9649d49491e3d046c56dd77fa3457770e22a517f372038f0','# Genuine native proofs')
terms=e['terms'];term=e['t'];ci=e['import_term'];oldF=e['oldF'];newF=e['newF'];oldU=e['oldU'];alignedU=e['alignedU'];actualU=e['actualU'];cs=e['cs'];spec=e['spec'];F=e['F']
# These two independently authored readers replay every finite P0 child and
# whole-PS proof. Their execution stops before negatives and file writes.
ps=prefix(M/'check-whole-reverse-ps-independent.py','f9743775f24c22ef8c2ddc58e546496164021704655441edcbdddb8109b3c447','\nnegative=[]')
assert ps['check'](ps['C'])[-1]==ps['I'](ps['actual'],ps['old'])
psformula=ci(ps['C'],ps['C']['output']);assert psformula==term('I',newF['PS'],oldF['PS'])
pt=prefix(H/'review_forward_output_pt_p0_assembly.py','032a51101582bcd7b5373006d77b5cd699dc72ed6a6b12d7383b5bd39909960f','\nnegative=[]')
assert pt['assembly'](pt['C'])==pt['I'](pt['common'],pt['np0'])
def load(path,pin):
 raw=path.read_bytes();assert len(raw)<=3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
PT=load(W/PTFILE,PTPIN)
ptspec={
'outer':(M/'native-u-output-pt-outer-supplier-certificate.json','0da303a9933526844833394b19cc7d927b6d8f488cfb1b7cb0272a143c6c3437'),
'subset':(M/'native-u-output-pt-subset-supplier-certificate.json','44f760859f0c894c5ea0b0e68a16a883b2e9953bfe2eba894d75b6b892cdba30'),
'well':(M/'native-u-output-pt-well-supplier-certificate.json','f37aa694ff784cbae4f4fc118449f7c4b98da8e9f2d873d5e7dc82d9d9399b61'),
'domains':spec['domains'],
'ops':(E/'native-gamma0-congruence-operations-certificate.json','6c1a1f09e6352562dd4fe34e6fc47e26871080eda845e45d440a05826a753f8a')}
for alias,(path,pin)in ptspec.items():pt['native'](pin,str(path.relative_to(W)))
assert PT['parent_pins']=={**{k:pin for k,(_,pin)in ptspec.items()},'p0':'95caaf69ec93074dce81c641b835618d6330f1fcbfa9765981da9d02baba2970'}
# Exact finite whole-PT consumer, not a source-axiom import.
cm=pt['local'](PT);out=[];imports=0
for j,r in enumerate(PT['proof']):
 if r['rule']=='IMPORT_CHECKED_PT_P0':assert set(r)=={'rule','formula'};f=pt['assembly'](pt['C']);imports+=1
 elif r['rule']=='CALL':assert r['parent']in ptspec;f=pt['call'](ptspec[r['parent']][1],r['export'],tuple(cm[x]for x in r['args']))
 elif r['rule']=='MP':
  a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;x,f=pt['im'](out[a]);assert x==out[b]
 else:assert r['rule']=='GEN';x,a=r['args'];assert type(a)is int and 0<=a<j and pt['ct'][cm[x]][0]=='NUM';f=pt['mk']('Q',cm[x],out[a])
 assert f==cm[r['formula']];out.append(f)
assert imports==1 and PT['endpoint']==len(out)-1 and out[-1]==cm[PT['output']]
ptformula=ci(PT,PT['output']);assert ptformula==term('I',oldF['PT'],newF['PT'])
# Replay both paid outer-U parents and their actual five-row composition.
outer=prefix(H/'review_old_u_four_outer.py','41e8c1ce71a6907c27d9174704198e5d2135982b8a5c5c7c098c5889ee3e4964',';neg=[]')
assert outer['check_link'](outer['L'])
outerformula=ci(outer['L'],outer['L']['output']);assert outerformula==term('I',oldU,alignedU)
# Non-P finite suppliers are actual replayed certificates.
r=H/'review_native_empty_relation_steps.py';re=prefix(r,'c4058807e8ae9eb19d45662e52bc4e8b84bca72ec5fa000e96040c2893cca9d1','SUBPIN=');replay=re['ns']['replay']
nspec={k:spec[k]for k in('domains','input_well','output_well','union')};nspec['ops']=ptspec['ops'];ncerts={};done={}
for alias,(path,pin)in nspec.items():
 c=load(path,pin);d,*_=replay(c);assert len(d)==len(c['templates']);ncerts[alias]=c;done[alias]=d

def native_formula(alias,name,args):
 c=ncerts[alias];s=done[alias][name];assert not s['guards'] and len(args)==len(s['parameters']);binding=dict(zip(s['parameters'],args))
 for a,b in s['disequalities']:
  x,y=terms[ci(c,a,binding)],terms[ci(c,b,binding)];assert x[0]==y[0]=='NUM'and x[1]!=y[1]
 return ci(c,s['output'],binding)
rows=[]
def emit(rule,f,**kw):
 assert len(rows)<50000 and len(terms)<50000 and time.monotonic()-START<25;rows.append({'rule':rule,**kw,'formula':f});return len(rows)-1
def call(alias,name,args=()):return emit('CALL',native_formula(alias,name,args),parent=alias,export=name,args=list(args))
def mp(a,b):
 z=terms[rows[a]['formula']];assert z[0]=='I'and z[1]==rows[b]['formula'];return emit('MP',z[2],args=[a,b])
def gen(x,p):assert terms[x][0]=='NUM';return emit('GEN',term('Q',x,rows[p]['formula']),args=[x,p])
checked={'PS':psformula,'PT':ptformula,'OUTER_U':outerformula}
leaves={}
for item in e['suppliers']:
 if item['field']=='PS':leaves[(item['input'],item['output'])]=('CHECKED','PS',())
 else:leaves[(item['input'],item['output'])]=(item['parent'],item['export'],tuple(term('NUM',x)for x in item['args']))
leaves[(oldF['PT'],newF['PT'])]=('CHECKED','PT',())
@lru_cache(None)
def prove(a,b):
 if a==b:return call('ops','gamma0Identity',(a,))
 if(a,b)in leaves:
  alias,name,args=leaves[(a,b)]
  if alias=='CHECKED':assert checked[name]==term('I',a,b);return emit('IMPORT_CHECKED_'+name,checked[name])
  q=call(alias,name,args);assert rows[q]['formula']==term('I',a,b);return q
 x,y=terms[a],terms[b];assert x[0]==y[0]
 if x[0]=='I':
  p=prove(y[1],x[1]);q=prove(x[2],y[2]);return mp(mp(call('ops','gamma0ImplicationCongruence',(x[1],y[1],x[2],y[2])),p),q)
 assert x[0]=='Q'and x[1]==y[1];p=gen(x[1],prove(x[2],y[2]));return mp(call('ops','distribution',(x[2],y[2],x[1])),p)
p=emit('IMPORT_CHECKED_OUTER_U',outerformula);q=prove(alignedU,actualU);last=mp(mp(call('ops','composition',(oldU,alignedU,actualU)),p),q);output=term('I',oldU,actualU);assert rows[last]['formula']==output
pins={k:pin for k,(_,pin)in nspec.items()};pins.update({'PS':spec['reverse_PS'][1],'PT':PTPIN,'OUTER_U':spec['outer'][1]})
packet={'format':'exact-whole-c2-u-forward-linked-v1','parent_pins':pins,'terms':terms,'proof':rows,'endpoint':last,'output':output,'definitions':{'OldU18676':oldU,'PaidOuterAlignedU1247':alignedU,'ActualU13199':actualU,'old_fields':oldF,'actual_fields':newF},'source_intake_sha256':'c44c68d16493bf35e9a33d8779fefa676b8a81eefaeffa1d6809f5257a7c369d','PT_independent_review_sha256':PTREVIEWPIN,'meaning':'Exact actual old C2 witness U18676 implies literal canonical C2 U13199 at the same free graph22. Actual finite PS/PT/outer and non-P proofs replayed. No C1 U9325, C2 existential assembly, X0 or Lean claim.'}
def check(c):
 assert c['parent_pins']==pins and c['definitions']==packet['definitions']and c['source_intake_sha256']==packet['source_intake_sha256']and c['PT_independent_review_sha256']==PTREVIEWPIN and c['terms']==terms
 out=[];refs=[]
 for j,r in enumerate(c['proof']):
  rule=r['rule']
  if rule.startswith('IMPORT_CHECKED_'):
   key=rule[len('IMPORT_CHECKED_'):];assert key in checked and set(r)=={'rule','formula'};f=checked[key];refs.append(key)
  elif rule=='CALL':f=native_formula(r['parent'],r['export'],r['args'])
  elif rule=='MP':
   a,b=r['args'];assert type(a)is type(b)is int and 0<=a<j and 0<=b<j;z=terms[out[a]];assert z[0]=='I'and z[1]==out[b];f=z[2]
  else:assert rule=='GEN';x,a=r['args'];assert type(a)is int and 0<=a<j and terms[x][0]=='NUM';f=term('Q',x,out[a])
  assert f==r['formula'];out.append(f)
 assert sorted(refs)==['OUTER_U','PS','PT'] and c['endpoint']==len(out)-1 and out[-1]==c['output']==output
check(packet);negative=[]
def reject(name,fn):
 c=copy.deepcopy(packet);fn(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
 else:raise AssertionError(('accepted',name))
for key in('PS','PT','OUTER_U'):
 j=next(j for j,r in enumerate(rows)if r['rule']=='IMPORT_CHECKED_'+key);reject('unpaid '+key,lambda c,j=j:c['proof'][j].__setitem__('rule','HYP'))
reject('forged PT pin',lambda c:c['parent_pins'].__setitem__('PT','0'*64))
reject('dropped input',lambda c:c.__setitem__('output',actualU))
reject('old P output',lambda c:c.__setitem__('output',term('I',oldU,alignedU)))
reject('input PS used for output PT',lambda c:c['definitions']['actual_fields'].__setitem__('PT',newF['PS']))
mi=next(j for j,r in enumerate(rows)if r['rule']=='MP');reject('self MP',lambda c:c['proof'][mi]['args'].__setitem__(0,mi))
for j,r in enumerate(rows):
 if r['rule']=='GEN':reject('wrong GEN '+str(j),lambda c,j=j:c['proof'][j]['args'].__setitem__(0,term('NUM',22)))
raw=(json.dumps(packet,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and time.monotonic()-START<25
p=H/'native-whole-c2-u-forward-linked-certificate.json';assert not p.exists();p.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'WHOLE_C2_U_NATIVE_REPLAY_PASS_PENDING_INDEPENDENT_ASSEMBLY_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'linked_rows':len(rows),'GEN_labels':[terms[r['args'][0]][1]for r in rows if r['rule']=='GEN'],'negative_controls':negative,'seconds':time.monotonic()-START,'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':packet['meaning']}
p=H/'native-whole-c2-u-forward-linked-generation.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
