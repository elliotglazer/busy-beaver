"""Four exact domain arrows after canonical U outer-binder alignment."""
from pathlib import Path
from functools import lru_cache
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent;W=H.parents[2];K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory';QM=W/'lanes/q-machine/viable-alternative';start=time.monotonic()
PINS={'domain':'c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089','ops':'65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'}
PATHS={'domain':QM/'native-domain-probe-schema-certificate.json','ops':K/'native-neighborhood-probe-change-certificate.json'}
def load(p,pin):
 raw=p.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
parents={k:load(PATHS[k],pin)for k,pin in PINS.items()}
p=M/'check-native-library-q218.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';rb=[]
for st in ast.parse(p.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 rb.append(st)
env={'__file__':str(p)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(p),'exec'),env);replay=env['ns']['replay'];native=[]
for key,c in parents.items():
 done,sz,dp,ct=replay(c);assert not ct.get('CODE_ALIAS_R00',0);native.append({'parent':key,'pin':PINS[key],'templates':len(done)})
terms=[];ix={}
def mk(*t):
 if t not in ix:assert len(terms)<50000;ix[t]=len(terms);terms.append(list(t))
 return ix[t]
def it(c,j,args=()):
 params=dict(args)
 @lru_cache(None)
 def go(i):
  if i in params:return params[i]
  t=c['terms'][i];return mk(*t)if t[0]in('NUM','VAR')else mk(t[0],go(t[1]),go(t[2]))
 return go(j)
N=lambda n:mk('NUM',n);I=lambda a,b:mk('I',a,b);Q=lambda z,a:mk('Q',N(z),a);R=lambda a,b:mk('R',N(a),N(b));F=N(1)
def imp(j):assert terms[j][0]=='I';return terms[j][1:]
def both(j):a,f=imp(j);assert f==F;a,nb=imp(a);b,f=imp(nb);assert f==F;return a,b
def allD(j,z):t=terms[j];assert t[0]=='Q'and terms[t[1]]==['NUM',z];return imp(t[2])
def exD(j,z):q,f=imp(j);assert f==F;t=terms[q];assert t[0]=='Q'and terms[t[1]]==['NUM',z];b,f=imp(t[2]);assert f==F;return both(b)
def fields(j):
 d29,j=allD(j,29);d30,j=allD(j,30);ws,j=imp(j);ps,j=imp(j);d31,j=exD(j,31);d32,j=exD(j,32);wt,j=both(j);pt,union=both(j);return [d29,d30,ws,ps,d31,d32,wt,pt,union]
SOURCE='ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7';sp=load(H/'native-canonical-u-existsupport4097-to32-linked-certificate.json',SOURCE)
TARGET='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';src=load(K/'x0-full-definition-block-v1.json',TARGET)
oldU=it(sp,sp['definitions']['OutputWholeU']);targetU=it(src,9325);old=fields(oldU);new=fields(targetU)
assert new==[it(src,j)for j in(723,728,3209,8084,1006,1011,4246,9292,9301)]
D=lambda row,k:Q(k,I(R(1,k),R(row,k)))
for idx,row,k,kk in[(0,29,25,30),(1,30,26,31),(4,31,27,32),(5,32,28,33)]:assert old[idx]==D(row,k)and new[idx]==D(row,kk)
SPECS=[('input_row29',29,30,25,new[0],old[0]),('input_support30',30,31,26,new[1],old[1]),('output_row31',31,27,32,old[4],new[4]),('output_support32',32,28,33,old[5],new[5])]
def callformula(parent,name,args):
 c=parents[parent];s=next(s for s in c['templates']if s['name']==name);assert len(args)==len(s['parameters']);mp=tuple(zip(s['parameters'],args));assert not s['guards']
 for a,b in s['disequalities']:
  aa=it(c,a,mp);bb=it(c,b,mp);assert terms[aa][0]==terms[bb][0]=='NUM'and terms[aa][1]!=terms[bb][1]
 return it(c,s['output'],mp)
proofs=[]
for name,row,probe_from,probe_to,A,C in SPECS:
 B=D(row,2);cf=callformula('ops','composition',(A,B,C));first=callformula('domain','domainFreshToProbe2',(N(row),N(probe_from)));second=callformula('domain','domainProbe2ToFresh',(N(row),N(probe_to)))
 assert first==I(A,B)and second==I(B,C)and cf==I(I(A,B),I(I(B,C),I(A,C)))
 rows=[{'rule':'CALL','parent':'ops','export':'composition','args':[A,B,C],'formula':cf},{'rule':'CALL','parent':'domain','export':'domainFreshToProbe2','args':[N(row),N(probe_from)],'formula':first},{'rule':'MP','args':[0,1],'formula':I(I(B,C),I(A,C))},{'rule':'CALL','parent':'domain','export':'domainProbe2ToFresh','args':[N(row),N(probe_to)],'formula':second},{'rule':'MP','args':[2,3],'formula':I(A,C)}]
 proofs.append({'name':name,'row':row,'probe_from':probe_from,'probe_to':probe_to,'proof':rows,'endpoint':4,'output':I(A,C)})
cert={'format':'exact-canonical-u-four-domain-arrows-v1','parent_pins':PINS,'terms':terms,'proofs':proofs,'source_U_pin':SOURCE,'canonical_X0_pin':TARGET,'definitions':{'AlignedIntermediateU':oldU,'CanonicalC1U9325':targetU,'old_fields':old,'canonical_fields':new},'meaning':'Four actual closed domain arrows through the checked probe2 schema. Universal row/support29/30 maps are canonical-to-intermediate; existential row/support31/32 maps are intermediate-to-canonical. Other five U fields and the full U implication remain open.'}
def check(c):
 assert c['parent_pins']==PINS and c['terms']==terms and c['source_U_pin']==SOURCE and c['canonical_X0_pin']==TARGET and len(c['proofs'])==4
 assert c['definitions']==cert['definitions']
 for item,expected in zip(c['proofs'],SPECS):
  name,row,k,kk,A,C=expected;assert(item['name'],item['row'],item['probe_from'],item['probe_to'])==(name,row,k,kk);done=[]
  for j,r in enumerate(item['proof']):
   if r['rule']=='CALL':
    assert(r['parent'],r['export'])in{('ops','composition'),('domain','domainFreshToProbe2'),('domain','domainProbe2ToFresh')};f=callformula(r['parent'],r['export'],tuple(r['args']))
   else:
    assert r['rule']=='MP';p,q=r['args'];assert type(p)is type(q)is int and 0<=p<j and 0<=q<j;left,f=imp(done[p]);assert left==done[q]
   assert f==r['formula'];done.append(f)
  assert len(done)==5 and item['endpoint']==4 and item['output']==done[4]==I(A,C)
check(cert);negative=[]
for mode in ('wrong_pin','receipt_import','new_rule','future_mp','reverse_input_row','reverse_input_support','reverse_output_row','reverse_output_support','bad_guard_row_equals_probe','wrong_source_field','wrong_target_field','omit_arrow','wrong_middle','skip_mp'):
 bad=copy.deepcopy(cert);p=bad['proofs'][0]
 if mode=='wrong_pin':bad['parent_pins']['domain']='0'*64
 elif mode=='receipt_import':p['proof'][1]['export']='accepted_review'
 elif mode=='new_rule':p['proof'][1]['rule']='ALPHA'
 elif mode=='future_mp':p['proof'][2]['args'][1]=4
 elif mode.startswith('reverse_'):
  i={'reverse_input_row':0,'reverse_input_support':1,'reverse_output_row':2,'reverse_output_support':3}[mode];a,b=imp(bad['proofs'][i]['output']);bad['proofs'][i]['output']=I(b,a)
 elif mode=='bad_guard_row_equals_probe':p['proof'][1]['args'][1]=N(29)
 elif mode=='wrong_source_field':p['proof'][0]['args'][0]=old[0]
 elif mode=='wrong_target_field':bad['proofs'][3]['proof'][3]['args'][1]=N(34)
 elif mode=='omit_arrow':bad['proofs'].pop()
 elif mode=='wrong_middle':p['proof'][0]['args'][1]=F
 else:p['endpoint']=3
 try:check(bad)
 except(AssertionError,KeyError,IndexError,StopIteration):negative.append(mode)
 else:raise AssertionError(mode)
assert time.monotonic()-start<25;raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
with(H/'native-canonical-u-four-domain-arrows-certificate.json').open('xb')as f:f.write(raw)
report={'status':'FOUR_NATIVE_DOMAIN_ARROWS_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'terms':len(terms),'arrows':4,'linked_rows':20,'native_parents':native,'directions':[{'name':n,'row':r,'from_probe':k,'to_probe':kk}for n,r,k,kk,_,_ in SPECS],'negative_controls':negative,'seconds':time.monotonic()-start,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Exact four domains only; no full C1 U implication.'}
with(H/'native-canonical-u-four-domain-arrows-generation.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
