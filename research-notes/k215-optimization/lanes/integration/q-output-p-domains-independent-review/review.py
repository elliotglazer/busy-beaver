"""Independent source/native/consumer review of output-P domain28/29 leaves."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
from collections import Counter
import ast,copy,hashlib,json,time,traceback
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2];OUT=HERE/'review.json';assert not OUT.exists()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
report={'utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':sha(Path(__file__))}
def budget():assert time.monotonic()-START<24

def run():
 source=W/'lanes/integration/q-canonical-output-p-intake/intake.py';assert sha(source)=='309b3cc393188cd2d3c43863f15312f134a8996010a79871dff97ec7412dff2f'
 setup=[]
 for st in ast.parse(source.read_text(encoding='utf-8-sig')).body:
  if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='npool'for t in st.targets):break
  setup.append(st)
 s={'__file__':str(source)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(source),'exec'),s)
 ts=s['ts'];mk=s['mk'];num=s['num'];I=s['I'];Q=s['Q'];pair=s['pair'];reader=s['reader'];free=s['free'];DOM=s['DOM']
 intake=W/'lanes/integration/q-canonical-output-p-intake/output-p-intake.json';assert sha(intake)=='2be21faced617af54569fff9584de5d31241d98400f58a3d39c558d334b7f2aa'
 expected={28:(s['CDR'],s['IDR']),29:(s['CDS'],s['IDS'])}
 assert expected=={28:(DOM(28,34),DOM(28,29)),29:(DOM(29,35),DOM(29,30))}
 parents={'domain':('lanes/q-machine/viable-alternative/native-domain-probe-schema-certificate.json','c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089'),'ops':('lanes/k-schema/viable-alternative/native-neighborhood-probe-change-certificate.json','65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c')}
 inv={};docs={}
 def load(path,pin,key):
  raw=path.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
  c=json.loads(raw);assert len(c['terms'])<50000;inv[str(key)]={'path':str(path.relative_to(W)).replace('\\','/'),'sha256':pin,'bytes':len(raw),'terms':len(c['terms'])};docs[key]=c;return c
 for key,(path,pin)in parents.items():load(W/path,pin,key)
 for n,pin in [(28,'96ea0fcb28183fffa52058d9681fbb008843416849cd144333f272f21d46e150'),(29,'53a364283ea205e6b5c1b0b9b2e08d3484406f2af750fe74028133ab0946dd1d')]:load(W/f'lanes/integration/q-output-p-guard-assembly/native-domain{n}-linked-certificate.json',pin,n)
 def source_check(c,n):
  at=reader(c);a,b=expected[n]
  assert c['format']=='enclosing-output-p-domain-linked-v1'and c['export']==f'canonicalOutputPRetainedDomain{n}ToIntermediateProbe'
  assert c['source_intake_sha256']==sha(intake)
  assert c['source_positions']=={'row':n,'retained_probe':n+6,'middle_probe':2,'intermediate_probe':n+1}
  assert {k:at(v)for k,v in c['definitions'].items()}=={'RetainedDomain':a,'Probe2Domain':DOM(n,2),'IntermediateDomain':b}
  assert at(c['output'])==I(a,b)and free(I(a,b))=={1,n}and len(c['proof'])==5 and c['endpoint']==4
 for n in (28,29):source_check(docs[n],n)
 checker=W/'lanes/logical-basis/bb195-metatheory/check-native-library-q218.py';assert sha(checker)=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
 nr=W/'lanes/equality-seed/full-q-n-calculus/review_native_implication_transport.py';assert sha(nr)=='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
 setup=[]
 for st in ast.parse(checker.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  setup.append(st)
 env={'__file__':str(checker)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(checker),'exec'),env);replay=env['ns']['replay'];native={};times={}
 for key in parents:
  budget();assert docs[key]['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
  t=time.monotonic();native[key],_,_,counts=replay(docs[key]);times[key]=time.monotonic()-t;assert not counts.get('CODE_ALIAS_R00',0)
 def consumer(c):
  assert c['parent_pins']=={k:p for k,(f,p)in parents.items()}and c['parent_files']=={k:f for k,(f,p)in parents.items()}
  get=reader(c);values=[];edges=[]
  for j,r in enumerate(c['proof']):
   args=r['args'];kind=r['rule']
   if kind=='CALL':
    key=r['parent'];name=r['export'];assert key in native and name in native[key]
    schema=native[key][name];old=docs[key];assert len(args)==len(schema['parameters'])and not schema['guards'];mapping=dict(zip(schema['parameters'],[get(k)for k in args]))
    @lru_cache(None)
    def inst(t):
     if t in mapping:return mapping[t]
     a=old['terms'][t]
     if a[0]=='NUM':return num(a[1])
     assert a[0]in('I','Q','R','E');return mk(a[0],inst(a[1]),inst(a[2]))
    for u,v in schema.get('disequalities',[]):
     u,v=ts[inst(u)],ts[inst(v)];assert u[0]==v[0]=='NUM'and u[1]!=v[1]
    result=inst(schema['output']);edge=[(key,name,schema['endpoint'])]
   elif kind=='MP':
    assert len(args)==2 and all(type(k)is int and 0<=k<j for k in args);a,b=pair(values[args[0]]);assert a==values[args[1]];result=b;edge=[('linked',None,k)for k in args]
   elif kind=='GEN':
    assert len(args)==2;v,k=args;assert type(k)is int and 0<=k<j;v=ts[get(v)];assert v[0]=='NUM';result=Q(v[1],values[k]);edge=[('linked',None,k)]
   else:raise AssertionError('unsupported '+kind)
   assert result==get(r['formula']);values.append(result);edges.append(edge)
  end=c['endpoint'];assert type(end)is int and 0<=end<len(values)and values[end]==get(c['output']);return edges
 closure={}
 for n in (28,29):
  edges=consumer(docs[n]);todo=[('linked',None,docs[n]['endpoint'])];seen=set();primitive=Counter()
  while todo:
   key,name,j=todo.pop()
   if(key,name,j)in seen:continue
   seen.add((key,name,j))
   if key=='linked':todo.extend(edges[j]);continue
   r=native[key][name]['proof'][j];kind=r['rule'];args=r['args']
   if kind=='CALL':ex=args[0];todo.append((key,ex,native[key][ex]['endpoint']))
   elif kind=='MP':todo.extend((key,name,k)for k in args)
   elif kind=='GEN':todo.append((key,name,args[1]))
   else:primitive[kind]+=1
  assert sum(k=='linked'for k,name,j in seen)==5 and {k for k,name,j in seen if k!='linked'}==set(parents)
  assert not(set(primitive)-{'R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218'})
  closure[n]={'linked_rows':5,'reachable_linked_rows':5,'reachable_total_rows':len(seen),'primitives':dict(primitive)}
 neg=[]
 def reject(label,fn):
  budget()
  try:fn()
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append(label)
  else:raise AssertionError('corruption accepted: '+label)
 for n in (28,29):
  def changed(edit,check=consumer,n=n):q=copy.deepcopy(docs[n]);edit(q);check(q)
  reject(f'{n} wrong source probe',lambda:changed(lambda q:q['source_positions'].__setitem__('retained_probe',n),lambda q:source_check(q,n)))
  reject(f'{n} dropped first implication',lambda:changed(lambda q:q.__setitem__('output',q['definitions']['IntermediateDomain']),lambda q:source_check(q,n)))
  reject(f'{n} unproved export',lambda:changed(lambda q:q['proof'][0].__setitem__('export','unproved')))
  reject(f'{n} unsupported import',lambda:changed(lambda q:q['proof'][0].__setitem__('rule','IMPORT_COMPONENT')))
  reject(f'{n} future MP',lambda:changed(lambda q:q['proof'][-1]['args'].__setitem__(0,5)))
  reject(f'{n} variable captured by probe',lambda:changed(lambda q:q['terms'].__setitem__(1,['NUM',n])))
 for name in ('domainFreshToProbe2','domainProbe2ToFresh'):
  bad=copy.deepcopy(docs['domain']);schema=next(t for t in bad['templates']if t['name']==name);assert schema['disequalities'];schema['disequalities'].pop(0)
  reject(name+' required native guard deleted',lambda:replay(bad))
 budget()
 report.update(status='INDEPENDENT_OUTPUT_P_DOMAINS_SOURCE_NATIVE_CONSUMPTION_PASS',source_prefix_sha256=sha(source),source_intake_sha256=sha(intake),directions={'28':'D(28,34) -> D(28,29)','29':'D(29,35) -> D(29,30)'},source_ancestry=s['paths'],native_parent_count=2,native_seconds=times,closures=closure,negative_controls=neg,inputs=inv,largest_input_bytes=max(x['bytes']for x in inv.values()),largest_input_terms=max(x['terms']for x in inv.values()),reviewer_authored_proof_dependencies=[],authorship_note='Reviewer authored source intake only. Root authored linked domain leaves; neither native supplier was authored by reviewer.',elapsed_seconds=time.monotonic()-START,scope='Exact two enclosing output-P domain arrows only. No full P/U or kernel claim.')
try:run()
except Exception as e:report.update(status='BOUNDED_REVIEW_FAILED_NOT_ACCEPTED',error=repr(e),traceback=traceback.format_exc(limit=7),elapsed_seconds=time.monotonic()-START)
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with OUT.open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k not in('inputs','source_ancestry')},indent=2))
