"""Independent bounded source16/130 codec, semantics and upgrade checks."""
from pathlib import Path
from datetime import datetime,timezone
from functools import lru_cache
import copy,hashlib,importlib.util,json
H=Path(__file__).resolve().parent;ROOT=H.parents[2];T=ROOT/'lanes/k-schema/viable-alternative';M=ROOT/'lanes/logical-basis/bb195-metatheory'
pins={'source16-q218-library130-format.txt':'4e606880a3433f21f99898d528daccb52dd4ac17f542616ca72bc4d5ccc75068','source16-q218-library130-v1.py':'c7ace911ce54a645c9e4964631e164e21292904a14ad41d7a58ed0d8cb121b42','source16-q218-library130-manifest.json':'3dc981ade74d584cb47b8dff6a095b3251f8cf1b3a73ce55931bbb715ddb0ed5','test_source16_q218_library130_v1.py':'328160fd75e61936d5f83830302152e223263a7cbb2036c45db0aa6100efe0f8','source16-q218-library130-check.json':'f8f0746a0e514fadf13e9cdc6dd1108037b187e228896f64607922b43332f26f'}
for f,h in pins.items():assert hashlib.sha256((T/f).read_bytes()).hexdigest()==h
spec=importlib.util.spec_from_file_location('review_source130',T/'source16-q218-library130-v1.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
manifest=json.loads((T/'source16-q218-library130-manifest.json').read_text());C=json.loads(m.LIBRARY.read_text());old=json.loads((M/'native-r-only-library-q218.json').read_text())
assert manifest['codec_sha256']==pins['source16-q218-library130-v1.py'] and manifest['library_sha256']==m.LIBRARY_PIN
assert m.TEMPLATES[:95]==old['templates'] and m.TERMS[:len(old['terms'])]==old['terms']
assert manifest['old95_mapping']==list(range(95)) and (manifest['field_count'],manifest['minimum_width'],manifest['minimum_radix'],manifest['call_kind_min'],manifest['call_kind_max'],manifest['kind_count'])==(16,8,256,0,129,130)
for i,s in enumerate(C['templates']):
 assert manifest['call_kinds'][i]=={'id':i,'name':s['name'],'arity':len(s['parameters']),'output_term':s['output'],'order_guard_count':len(s['guards']),'disequality_count':len(s['disequalities'])}
assert max(s['disequality_count'] for s in manifest['call_kinds'])==29
# Independent layout equations and decoder, with no imports from the codec.
def pack(rows,v,roots):
 return {'n':len(rows),'width':v,'root0':roots[0],'root1':roots[1],'value':sum(x*pow(2,v*j) for j,x in enumerate(x for r in rows for x in r))}
def unpack(p):
 n,v=p['n'],p['width'];assert n>=1 and v>=8 and 0<=p['root0']<n and 0<=p['root1']<=n
 y=p['value'];ds=[]
 for _ in range(16*n):y,x=divmod(y,1<<v);ds.append(x)
 assert y==0
 return [ds[16*i:16*i+16] for i in range(n)],(p['root0'],p['root1'])
layout=[[0,k,0,0,0,0,*([0]*6),len(s['parameters']),0,0,0] for k,s in enumerate(C['templates'])]
p=m.encode(layout,width=8);assert p==pack(layout,8,(129,130)) and m.decode(p)==unpack(p)==(layout,(129,130))
# An independent exact numeric evaluator, capped before every multiplication.
def I(a,b):
 assert max(a.bit_length(),b.bit_length())<32760
 return 2*(a+b)*(a+b+1)+4*b
def Q(a,b):return I(b,a)+2
def numout(k,args):
 s=C['templates'][k];env=dict(zip(s['parameters'],args));assert len(args)==len(s['parameters'])
 @lru_cache(None)
 def ev(i):
  if i in env:return env[i]
  t=C['terms'][i]
  if t[0]=='NUM':return t[1]
  assert t[0] in ('I','Q','R','E');a,b=ev(t[1]),ev(t[2])
  return Q(a,b) if t[0]=='Q' else I(a,b)+{'I':0,'R':1,'E':3}[t[0]]
 assert all(ev(a)<=ev(b) for a,b in s['guards']) and all(ev(a)!=ev(b) for a,b in s['disequalities'])
 return ev(s['output'])
valid=[]
for k,args in [(0,[0,0,0]),(12,[0,0])]:
 f=numout(k,args);row=[0,k,f,0,0,0,*args,*([0]*(6-len(args))),len(args),0,0,0];p=m.encode([row]);assert m.validate(p)['conclusions']==[f];valid.append('CALL'+str(k))
# A real closed CALL from the post95 extension, when present, has tiny output16.
k=next(i for i,s in enumerate(C['templates']) if s['name']=='nativeZeroIrreflexivityCodeIdentity');assert k>=95
f=numout(k,[]);assert f==16
p=m.encode([[0,k,f,0,0,0,*([0]*6),0,0,0,0]]);assert m.validate(p)['status']=='valid';valid.append('post95_zero_IRR_CALL'+str(k))
# Reuse exact independently reviewed primitive validator for all AX forms.
spec=importlib.util.spec_from_file_location('review_primitive218',T/'packed-native-proof-q218-r00-v1.py');pv=importlib.util.module_from_spec(spec);spec.loader.exec_module(pv)
def ax(k,args):return [3,k,pv.ax_formula(k,list(args)+[0]*(4-len(args))),0,0,0,*args,*([0]*(6-len(args))),len(args),0,0,0]
args9={1:(0,0),2:(0,1,0),3:(0,1,2),4:(0,1,2),5:(0,1),6:(0,0,0),7:(0,1),8:(0,0,1),9:(0,0,0,0)}
maxbits=0
for k,args in args9.items():
 row=ax(k,args);p=m.encode([row]);assert p==pack([row],p['width'],(0,1));assert m.validate(p)['conclusions']==[row[2]];valid.append('AX'+str(k));maxbits=max(maxbits,p['value'].bit_length())
rows=[ax(9,(0,0,0,0))];rows.append([2,0,Q(0,rows[0][2]),0,0,0,*([0]*10)]);rows.append(ax(6,(0,0,0)))
for major,minor in [(2,1),(3,1)]:
 f=next(x for x in range(1000) if I(rows[minor][2],x)==rows[major][2]);rows.append([1,0,f,major,minor,0,*([0]*10)])
p=m.encode(rows,roots=(3,4));assert m.validate(p)['conclusions']==[48,2];assert m.decode(p)==unpack(p);valid.append('AX_GEN_MP_two_roots')
# Widening copies fields, including the zero conclusion and sentinel semantics.
upgrade=[]
small=[[0,0,0,0,0,0,*([0]*6),3,0,0,0]]
for width in [4,7,8,16]:
 before=m.encode(small,width=width,min_width=4,kind_count=95,roots=(0,1));after=m.upgrade95(before)
 assert after==pack(small,max(width,8),(0,1)) and m.validate(after)['conclusions']==[0]
 assert (after['value']==before['value'])==(width>=8);upgrade.append(width)
# Upgrade is structural, not a semantic validity oracle.
badsmall=copy.deepcopy(small);badsmall[0][2]=1;after=m.upgrade95(m.encode(badsmall,width=4,min_width=4,kind_count=95));assert m.validate(after)['status']=='invalid'
# Source semantic and layout rejection controls.
negative=[]
def reject(name,fn):
 try:r=fn()
 except (m.Invalid,m.Limit):negative.append(name);return
 assert isinstance(r,dict) and r.get('status')=='invalid',name;negative.append(name)
for k in [128,129]:reject('kind'+str(k)+'_width7',lambda k=k:m.encode([layout[k]],width=7,min_width=4))
reject('kind130',lambda:m.call(130,[],0));reject('negative_kind',lambda:m.call(-1,[],0));reject('boolean_kind',lambda:m.call(True,[],0))
for name,j,x in [('arity',12,0),('reserved',15,1),('call_p',3,1),('unknown_tag',0,4),('negative',2,-1),('boolean',2,True),('unused_arg',11,1)]:
 rr=copy.deepcopy(small);rr[0][j]=x;reject(name,lambda rr=rr:m.encode(rr))
base=m.encode(small)
for name,changes in [('bad_first_root',{'root0':1}),('bad_second_root',{'root1':2}),('width7',{'width':7}),('high_tail',{'value':base['value']+(1<<(16*base['width']))})]:
 pp=dict(base);pp.update(changes);reject(name,lambda pp=pp:m.decode(pp))
reject('dummy129_freshness',lambda:m.validate(m.encode([layout[129]])))
reject('post95_as_old95',lambda:m.upgrade95(m.encode([layout[129]])))
for name,index,field,value in [('forward_GEN',1,3,1),('forward_MP',4,3,4),('wrong_GEN',1,2,0),('wrong_MP',4,2,3)]:
 rr=copy.deepcopy(rows);rr[index][field]=value
 reject(name,lambda rr=rr:m.validate(m.encode(rr)))
# Distinct bounded limit outcomes.
caps=[]
for attr,limit,action in [('MAX_EVALUATIONS',0,lambda:m.validate(m.encode(small))),('MAX_SECONDS',0,lambda:m.validate(m.encode(small))),('MAX_NUMERAL_BITS',4,lambda:m.validate(m.encode([ax(7,(0,1))]))),('MAX_PACKET_BITS',64,lambda:m.encode(small))]:
 oldv=getattr(m,attr);setattr(m,attr,limit)
 try:
  try:r=action();assert r['status']=='limit';caps.append((attr,r['reason']))
  except m.Limit as ex:caps.append((attr,str(ex)))
 finally:setattr(m,attr,oldv)
result={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_SOURCE16_130_PASS','pins':pins,'manifest_entries_checked':130,'layout_ids_checked':130,'old95_identity_checked':95,'valid_semantic_cases':valid,'upgrade_widths_checked':upgrade,'invalid_upgrade_remains_invalid':True,'negative_controls':negative,'limit_controls':caps,'largest_semantic_packet_bits':maxbits,'scope':'Bounded source16 encoding, exact library semantics, and conditional95-to130 repacking. No full-Q source-history bound or130 primitive emission.'}
out=H/'source16-130-independent-check.json';assert not out.exists();out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
