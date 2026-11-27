"""Independent source, native and linked audit of canonical output-P Gamma4."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
D=W/'lanes/integration/q-output-p-gamma4';OUT=HERE/'review.json';assert not OUT.exists()
PIN='9369a1ce0906321db6c611ad7963fc6f3d005fdcb21f5ef8b638a2296d98b909';OPS='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();report={'utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':sha(Path(__file__))}
def budget():assert time.monotonic()-START<24,'bounded Gamma4 review deadline'
def run():
 src=W/'lanes/integration/q-canonical-output-p-intake/intake.py';assert sha(src)=='309b3cc393188cd2d3c43863f15312f134a8996010a79871dff97ec7412dff2f'
 setup=[]
 for st in ast.parse(src.read_text(encoding='utf-8-sig')).body:
  if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='npool'for t in st.targets):break
  setup.append(st)
 s={'__file__':str(src)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(src),'exec'),s)
 ts=s['ts'];mk=s['mk'];num=s['num'];I=s['I'];Q=s['Q'];F=s['F'];N=s['N'];AND=s['BOTH'];sub=s['sub'];pair=s['pair'];both=s['both'];qr=s['qr'];free=s['free'];reader=s['reader'];cx=s['cx'];cf=s['cf']
 rd=s['TraceRead']();ED=lambda v,d,b:N(Q(v,N(AND(d,b))))
 A=s['iclauses'][4];Z=s['cclauses'][4]
 assert A==cf(2327)and Z==sub(cx(8711),33,28)and sub(Z,34,29)==Z and free(A)==free(Z)=={1,28}
 def ex(j):
  v,b=qr(rd.neg(j));d,p=both(rd.neg(b));rd.dom(d,v);return v,d,p
 def rename_ex(j,a,x):
  v,b=qr(rd.neg(j));assert v==a and x not in free(j);return N(Q(x,sub(b,a,x)))
 z=rename_ex(Z,35,30);v,dc30,rest=ex(z);assert v==30;rest=rename_ex(rest,36,31);v,dc31,payload_c=ex(rest);assert v==31
 Za=ED(30,dc30,rest);Wc,Fc=both(payload_c)
 v,di30,rest=ex(A);assert v==30;v,di31,payload_i=ex(rest);assert v==31;Wi,Fi=both(payload_i)
 Am=ED(30,dc30,ED(31,dc31,payload_i))
 for w in(Wi,Wc):rd.well(w,30,31)
 filters=[]
 def parse_filter(j):
  x,b=rd.alld(j);y,b=rd.alld(b);out,condition=rd.iff(b);source,nb=both(condition);rd.app(out,30,x,y);rd.app(source,28,x,y);rd.nb(nb,x,y)
  return {'members':[x,y],'output_relation':30,'source_relation':28,'Nb_probe':4096,'Nb_directions':['outgoing','incoming']},nb
 for label,j,xy in[('canonical_aligned',Fc,[37,38]),('intermediate',Fi,[32,33])]:
  f,nb=parse_filter(j);assert f['members']==xy;filters.append({'side':label,**f})
 assert [dc30,dc31,di30,di31]==[s['DOM'](r,p)for r,p in[(30,36),(31,37),(30,31),(31,32)]]
 names='A Z Za Am Wi Wc Fi Fc payload_i payload_c di30 di31 dc30 dc31'.split();here=locals();EXPECTED={k:here[k]for k in names}
 POS={'clause_index':4,'canonical_output_P':9292,'intermediate_output_P':2923,'canonical_P0':9286,'intermediate_P0':2917,'original_canonical_clause':8711,'intermediate_clause':2327,'ambient_substitution':[33,28],'support_substitution_identity':[34,29]}
 SP={'canonical_X0':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','intermediate_U':'ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7','field_intake':'d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148','output_intake':'2be21faced617af54569fff9584de5d31241d98400f58a3d39c558d334b7f2aa'}
 endpoints={'witness':('Za','Z'),'output_well':('Wi','Wc'),'filter':('Fi','Fc')}
 reused=set()
 inv={};docs={};native={};native_seconds={};maps={}
 def load(path,pin,key):
  raw=path.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
  c=json.loads(raw);assert len(c['terms'])<50000;docs[key]=c;maps[key]=reader(c);inv[key]={'path':str(path.relative_to(W)).replace('\\','/'),'sha256':pin,'bytes':len(raw),'terms':len(c['terms'])};return c
 c=load(D/'native-output-gamma4-complete-linked-certificate.json',PIN,'complete')
 assert set(c['parent_files'])==set(c['parent_pins'])==set(endpoints)|{'domain','ops'}
 for key,path in c['parent_files'].items():
  p=(W/path).resolve();assert p.is_relative_to(W.resolve());load(p,c['parent_pins'][key],key)
 assert c['parent_pins']['ops']==OPS
 def source_check(q):
  at=reader(q);assert q['format']=='complete-canonical-output-p-gamma4-linked-v1'and q['export']=='intermediateOutputPGamma4ToCanonical'
  assert q['source_pins']==SP and q['source_positions']==POS
  assert {k:at(v)for k,v in q['definitions'].items()}==EXPECTED
  assert at(q['output'])==I(A,Z)and len(q['proof'])==97 and q['endpoint']==96
 source_check(c)
 for key,(a,b)in endpoints.items():
  q=docs[key];at=maps[key];root=q['templates'][-1]
  assert q['templates'][:97]==docs['ops']['templates']and q['terms'][:len(docs['ops']['terms'])]==docs['ops']['terms']
  assert q['source_positions']==POS
  for field,pin in [('canonical_X0_pin',SP['canonical_X0']),('source_U_pin',SP['intermediate_U']),('field_intake_pin',SP['field_intake']),('parent_certificate_sha256',OPS)]:assert q[field]==pin
  assert {k:at(v)for k,v in q['definitions'].items()}==EXPECTED
  assert q['roots']==[root['name']]==['canonicalOutputPGamma4_'+key]
  assert not root['parameters']and not root['guards']and at(root['output'])==I(EXPECTED[a],EXPECTED[b])
  assert all(q['terms'][u][0]==q['terms'][v][0]=='NUM'and q['terms'][u][1]!=q['terms'][v][1]for u,v in root['disequalities'])
 checker=W/'lanes/logical-basis/bb195-metatheory/check-native-library-q218.py';assert sha(checker)=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
 nreader=W/'lanes/equality-seed/full-q-n-calculus/review_native_implication_transport.py';assert sha(nreader)=='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
 setup=[]
 for st in ast.parse(checker.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  setup.append(st)
 env={'__file__':str(checker)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(checker),'exec'),env);replay=env['ns']['replay']
 for key,q in docs.items():
  if key=='complete':continue
  budget();assert q['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
  t=time.monotonic();done,_,_,counts=replay(q);native_seconds[key]=time.monotonic()-t
  assert not counts.get('CODE_ALIAS_R00',0);native[key]=done
 def consumer(q):
  assert q['parent_pins']==c['parent_pins']and q['parent_files']==c['parent_files'];get=reader(q);values=[];edges=[]
  for j,row in enumerate(q['proof']):
   args=row['args'];kind=row['rule']
   if kind=='CALL':
    key=row['parent'];name=row['export'];assert key in native and isinstance(name,str)and name in native[key]
    schema=native[key][name];old=docs[key];assert len(args)==len(schema['parameters'])and not schema['guards']
    mapping=dict(zip(schema['parameters'],[get(k)for k in args]))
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
    assert len(args)==2 and all(type(k)is int and 0<=k<j for k in args);ma,mi=args;aa,bb=pair(values[ma]);assert aa==values[mi];result=bb;edge=[('complete',None,k)for k in args]
   elif kind=='GEN':
    assert len(args)==2;v,prior=args;assert type(prior)is int and 0<=prior<j;v=ts[get(v)];assert v[0]=='NUM';result=Q(v[1],values[prior]);edge=[('complete',None,prior)]
   else:raise AssertionError('unproved linked rule '+kind)
   assert result==get(row['formula']);values.append(result);edges.append(edge)
  end=q['endpoint'];assert type(end)is int and 0<=end<len(values)and values[end]==get(q['output']);return edges
 edges=consumer(c);seen=set();todo=[('complete',None,c['endpoint'])];primitive=Counter()
 while todo:
  key,name,j=todo.pop()
  if(key,name,j)in seen:continue
  seen.add((key,name,j))
  if key=='complete':todo.extend(edges[j]);continue
  r=native[key][name]['proof'][j];kind=r['rule'];args=r['args']
  if kind=='CALL':ex=args[0];todo.append((key,ex,native[key][ex]['endpoint']))
  elif kind=='MP':todo.extend((key,name,k)for k in args)
  elif kind=='GEN':todo.append((key,name,args[1]))
  else:primitive[kind]+=1
 assert sum(key=='complete'for key,name,j in seen)==97
 assert {key for key,name,j in seen if key!='complete'}==set(native)
 component_rows={}
 for key in endpoints:
  rr=docs[key]['templates'][-1];used=sum(k==key and n==rr['name']for k,n,j in seen);assert used==len(rr['proof']);component_rows[key]={'rows':len(rr['proof']),'reachable':used,'guards':len(rr['disequalities'])}
 assert not(set(primitive)-{'R8','H1','H2','H3','H4','H5','H6','SYM','GATE_Q218'})
 negative=[]
 def reject(label,fn):
  budget()
  try:fn()
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(label)
  else:raise AssertionError('corruption accepted: '+label)
 def source_bad(edit):q=copy.deepcopy(c);edit(q);source_check(q)
 def linked_bad(edit):q=copy.deepcopy(c);edit(q);consumer(q)
 reject('wrong original source clause',lambda:source_bad(lambda q:q['source_positions'].__setitem__('original_canonical_clause',9094)))
 reject('changed full filter body',lambda:source_bad(lambda q:q['definitions'].__setitem__('Fi',q['definitions']['Wi'])))
 reject('output Well replaced by filter',lambda:source_bad(lambda q:q['definitions'].__setitem__('Wi',q['definitions']['Fi'])))
 reject('canonical target alone as theorem',lambda:source_bad(lambda q:q.__setitem__('output',q['definitions']['Z'])))
 reject('unproved native export',lambda:linked_bad(lambda q:q['proof'][0].__setitem__('export','unproved')))
 reject('unsupported import axiom',lambda:linked_bad(lambda q:q['proof'][0].__setitem__('rule','IMPORT_COMPONENT')))
 reject('future MP premise',lambda:linked_bad(lambda q:next(r for r in q['proof']if r['rule']=='MP')['args'].__setitem__(0,len(q['proof']))))
 reject('future GEN premise',lambda:linked_bad(lambda q:next(r for r in q['proof']if r['rule']=='GEN')['args'].__setitem__(1,len(q['proof']))))
 def wrong_output_witness():
  x,b=rd.alld(Fi);y,b=rd.alld(b);a,b=rd.iff(b);rd.app(a,31,x,y)
 reject('support used as output relation',wrong_output_witness)
 f,nb=parse_filter(Fi);outgoing,incoming=both(nb);x,y=f['members']
 reject('incoming Nb omitted',lambda:rd.nb(outgoing,x,y))
 reject('outgoing duplicated instead of incoming Nb',lambda:rd.nb(AND(outgoing,outgoing),x,y))
 for key in endpoints:
  q=copy.deepcopy(docs[key]);assert q['templates'][-1]['disequalities'];q['templates'][-1]['disequalities'].pop(0)
  reject(key+' required native guard deleted',lambda q=q:replay(q))
 budget()
 report.update(status='INDEPENDENT_OUTPUT_P_GAMMA4_SOURCE_NATIVE_AND_CONSUMPTION_PASS',certificate_sha256=PIN,export=c['export'],source_direction='intermediate2327 -> S(canonical8711,33,28)',source_prefix_sha256=sha(src),source_positions=POS,free_labels=[1,28],source_definition_count=len(EXPECTED),shared_output_witnesses=[30,31],full_filters=filters,native_parent_count=len(native),native_replay_seconds=native_seconds,consumer_rows=97,reachable_consumer_rows=97,component_rows=component_rows,reachable_total_rows=len(seen),reachable_primitives=dict(primitive),negative_controls=negative,inputs=inv,largest_input_bytes=max(v['bytes']for v in inv.values()),largest_input_terms=max(v['terms']for v in inv.values()),exact_reused_supplier_keys=sorted(reused),reused_supplier_source_definitions_checked=True,reviewer_authored_proof_dependencies=[],authorship_note='Reviewer authored the reused source intake and grammar. None of the five proof-parent certificates was authored by this reviewer.',metadata_note='Z denotes the canonical target and A the intermediate source; endpoint is I(A,Z).',elapsed_seconds=time.monotonic()-START,scope='One exact output-P Gamma4 implication. No complete output-P/P0/U/X0, theory calibration, machine or kernel theorem. No producer checker import or proof-tree expansion.')
try:run()
except Exception as e:report.update(status='BOUNDED_REVIEW_FAILED_NOT_ACCEPTED',error=repr(e),traceback=traceback.format_exc(limit=6),elapsed_seconds=time.monotonic()-START)
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with OUT.open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k not in('inputs','component_rows','native_replay_seconds')},indent=2))
