"""Independent source, native and linked audit of canonical output-P Gamma5."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
D=W/'lanes/integration/q-output-p-gamma5';OUT=HERE/'review.json';assert not OUT.exists()
PIN='fb6c3e29747ca6fdb538132ea9754570a487e8a55c5fbc43bd3afbe38c0eb3eb';OPS='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();report={'utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':sha(Path(__file__))}
def budget():assert time.monotonic()-START<24,'bounded Gamma5 review deadline'
def run():
 src=W/'lanes/integration/q-canonical-output-p-intake/intake.py';assert sha(src)=='309b3cc393188cd2d3c43863f15312f134a8996010a79871dff97ec7412dff2f'
 setup=[]
 for st in ast.parse(src.read_text(encoding='utf-8-sig')).body:
  if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='npool'for t in st.targets):break
  setup.append(st)
 s={'__file__':str(src)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(src),'exec'),s)
 ts=s['ts'];mk=s['mk'];num=s['num'];I=s['I'];Q=s['Q'];F=s['F'];N=s['N'];AND=s['BOTH'];sub=s['sub'];pair=s['pair'];both=s['both'];qr=s['qr'];free=s['free'];reader=s['reader'];cx=s['cx'];cf=s['cf']
 rd=s['TraceRead']();ED=lambda v,d,b:N(Q(v,N(AND(d,b))))
 G0=s['cclauses'][5];ULT=s['iclauses'][5]
 assert G0==sub(cx(8745),33,28)and ULT==cf(2376)and sub(G0,34,29)==G0 and free(G0)==free(ULT)=={1,28}
 def ex(j):
  v,b=qr(rd.neg(j));d,p=both(rd.neg(b));rd.dom(d,v);return v,d,p
 def rename_ex(j,a,x):
  v,b=qr(rd.neg(j));assert v==a and x not in free(j);return N(Q(x,sub(b,a,x)))
 def rename_two_all(j,a,b,x,y):
  v,body=qr(j);assert v==a and x not in free(j);d,rest=pair(sub(body,a,x));w,body=qr(rest);assert w==b and y not in free(rest)
  return Q(x,I(d,Q(y,sub(body,b,y))))
 def alld(j,v):
  w,b=qr(j);assert w==v;d,b=pair(b);rd.dom(d,v);return d,b
 G1=rename_two_all(G0,35,36,30,31)
 d30,b=alld(G1,30);d31,C0=alld(b,31);e30,b=alld(ULT,30);e31,C3=alld(b,31)
 # Both bodies are directly existential: there is no parameter-Well antecedent.
 v,d,b=ex(C0);assert v==37;v,d,b=ex(C3);assert v==32
 z=rename_ex(C0,37,32);v,dr,rest=ex(z);rest=rename_ex(rest,38,33);v,ds,wf0=ex(rest);assert v==33
 C1=ED(32,dr,rest);W0,F0=both(wf0)
 v,er,rest=ex(C3);assert v==32;v,es,wf1=ex(rest);assert v==33;W1,F1=both(wf1)
 C2=ED(32,er,ED(33,es,wf0))
 for w in(W0,W1):rd.well(w,32,33)
 def check_gamma(j,x,y):
  a,b=both(rd.neg(j));rd.nb(a,x,30);rd.nb(b,y,31)
 def parse_filter(j):
  x,b=rd.alld(j);y,b=rd.alld(b);out,condition=rd.iff(b);source,gamma=both(condition);rd.app(out,32,x,y);rd.app(source,28,x,y);check_gamma(gamma,x,y)
  return {'members':[x,y],'output_relation':32,'source_relation':28,'object_parameters':[30,31],'Nb_probe':4096,'condition':'NOT(Nb(x,30) AND Nb(y,31))'},gamma
 filters=[]
 for label,j,xy in[('canonical_aligned',F0,[39,40]),('intermediate',F1,[34,35])]:
  f,gamma=parse_filter(j);assert f['members']==xy;filters.append({'side':label,**f})
 assert [d30,d31,e30,e31,dr,ds,er,es]==[s['DOM'](r,p)for r,p in[(30,36),(31,37),(30,31),(31,32),(32,38),(33,39),(32,33),(33,34)]]
 names='G0 G1 ULT C0 C1 C2 C3 W0 W1 F0 F1 wf0 wf1 d30 d31 e30 e31 dr ds er es'.split();here=locals();EXPECTED={k:here[k]for k in names}
 POS={'clause_index':5,'intermediate_gamma5':2376,'original_canonical_gamma5':8745,'intermediate_p0':2917,'canonical_p0':9286,'whole_p0_substitution':[33,28]}
 SP={'canonical_X0':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','intermediate_U':'ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7','field_intake':'d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148','output_p_intake':'2be21faced617af54569fff9584de5d31241d98400f58a3d39c558d334b7f2aa'}
 endpoints={'outer':('G1','G0'),'witness':('C1','C0'),'filter':('F1','F0'),'output_well':('W1','W0')}
 # Independently reconstruct the complete original Gamma0 supplier interface.
 def gamma0_interface():
  A=s['iclauses'][0];Z=s['cclauses'][0];assert A==cf(1957)and Z==sub(cx(8354),33,28)
  Zp=rename_two_all(Z,35,36,30,31)
  dc30,b=alld(Zp,30);dc31,b=alld(b,31);PWc,Cc=pair(b)
  di30,b=alld(A,30);di31,b=alld(b,31);PWi,Ci=pair(b)
  z=rename_ex(Cc,37,32);v,dc32,rest=ex(z);rest=rename_ex(rest,38,33);v,dc33,payload_c=ex(rest)
  Ca=ED(32,dc32,rest);Wc,Fc=both(payload_c)
  v,di32,rest=ex(Ci);assert v==32;v,di33,payload_i=ex(rest);assert v==33;Wi,Fi=both(payload_i)
  Cm=ED(32,dc32,ED(33,dc33,payload_i))
  for w,r,t in[(PWc,30,31),(PWi,30,31),(Wc,32,33),(Wi,32,33)]:rd.well(w,r,t)
  for j in(Fc,Fi):
   x,b=rd.alld(j);y,b=rd.alld(b);out,condition=rd.iff(b);source,param=both(condition);rd.app(out,32,x,y);rd.app(source,28,x,y);rd.app(param,30,x,y)
  names='A Z Zp Ci Cm Ca Cc PWi PWc Wi Wc Fi Fc payload_i payload_c di30 di31 dc30 dc31 di32 di33 dc32 dc33'.split();loc=locals();return {k:loc[k]for k in names}
 oldexp=gamma0_interface();assert oldexp['Wi']==W1 and oldexp['Wc']==W0
 oldpos={'clause_index':0,'canonical_output_P':9292,'intermediate_output_P':2923,'canonical_P0':9286,'intermediate_P0':2917,'original_canonical_clause':8354,'intermediate_clause':1957,'ambient_substitution':[33,28],'support_substitution_identity':[34,29]}
 reused={'output_well'}
 inv={};docs={};native={};native_seconds={};maps={}
 def load(path,pin,key):
  raw=path.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
  c=json.loads(raw);assert len(c['terms'])<50000;docs[key]=c;maps[key]=reader(c);inv[key]={'path':str(path.relative_to(W)).replace('\\','/'),'sha256':pin,'bytes':len(raw),'terms':len(c['terms'])};return c
 c=load(D/'native-output-gamma5-complete-linked-certificate.json',PIN,'complete')
 assert set(c['parent_files'])==set(c['parent_pins'])==set(endpoints)|{'domain','ops'}
 for key,path in c['parent_files'].items():
  p=(W/path).resolve();assert p.is_relative_to(W.resolve());load(p,c['parent_pins'][key],key)
 assert c['parent_pins']['ops']==OPS
 def source_check(q):
  at=reader(q);assert q['format']=='complete-canonical-output-p-gamma5-linked-v1'and q['export']=='intermediateOutputPGamma5ToCanonical'
  assert q['source_pins']==SP and q['source_positions']==POS
  assert {k:at(v)for k,v in q['definitions'].items()}==EXPECTED
  assert at(q['output'])==I(ULT,G0)and len(q['proof'])==135 and q['endpoint']==134
 source_check(c)
 for key,(a,b)in endpoints.items():
  q=docs[key];at=maps[key];root=q['templates'][-1]
  assert q['templates'][:97]==docs['ops']['templates']and q['terms'][:len(docs['ops']['terms'])]==docs['ops']['terms']
  assert q['source_positions']==(oldpos if key in reused else POS)
  if key not in reused:assert q['component_endpoints']==[a,b]and q['output_p_intake_pin']==SP['output_p_intake']
  for field,pin in [('canonical_X0_pin',SP['canonical_X0']),('source_U_pin',SP['intermediate_U']),('field_intake_pin',SP['field_intake']),('parent_certificate_sha256',OPS)]:assert q[field]==pin
  assert {k:at(v)for k,v in q['definitions'].items()}==(oldexp if key in reused else EXPECTED)
  assert q['roots']==[root['name']]==[('canonicalOutputPGamma0_'if key in reused else'outputPGamma5_')+key]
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
 assert sum(key=='complete'for key,name,j in seen)==135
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
 reject('wrong original source clause',lambda:source_bad(lambda q:q['source_positions'].__setitem__('original_canonical_gamma5',9094)))
 reject('changed full filter body',lambda:source_bad(lambda q:q['definitions'].__setitem__('F1',q['definitions']['W1'])))
 reject('output Well replaced by filter',lambda:source_bad(lambda q:q['definitions'].__setitem__('W1',q['definitions']['F1'])))
 reject('canonical target alone as theorem',lambda:source_bad(lambda q:q.__setitem__('output',q['definitions']['G0'])))
 reject('unproved native export',lambda:linked_bad(lambda q:q['proof'][0].__setitem__('export','unproved')))
 reject('unsupported import axiom',lambda:linked_bad(lambda q:q['proof'][0].__setitem__('rule','IMPORT_COMPONENT')))
 reject('future MP premise',lambda:linked_bad(lambda q:next(r for r in q['proof']if r['rule']=='MP')['args'].__setitem__(0,len(q['proof']))))
 reject('future GEN premise',lambda:linked_bad(lambda q:next(r for r in q['proof']if r['rule']=='GEN')['args'].__setitem__(1,len(q['proof']))))
 def wrong_output_witness():
  x,b=rd.alld(F1);y,b=rd.alld(b);a,b=rd.iff(b);rd.app(a,33,x,y)
 reject('support used as output relation',wrong_output_witness)
 f,gamma=parse_filter(F1);x,y=f['members'];left,right=both(rd.neg(gamma))
 reject('outer negation omitted',lambda:check_gamma(rd.neg(gamma),x,y))
 reject('object parameters swapped',lambda:rd.nb(left,x,31))
 outgoing,incoming=both(left)
 reject('incoming Nb omitted',lambda:rd.nb(outgoing,x,30))
 reject('object-domain body replaced by Well antecedent',lambda:ex(I(W1,C3)))
 for key in endpoints:
  q=copy.deepcopy(docs[key]);assert q['templates'][-1]['disequalities'];q['templates'][-1]['disequalities'].pop(0)
  reject(key+' required native guard deleted',lambda q=q:replay(q))
 budget()
 report.update(status='INDEPENDENT_OUTPUT_P_GAMMA5_SOURCE_NATIVE_AND_CONSUMPTION_PASS',certificate_sha256=PIN,export=c['export'],source_direction='intermediate2376 -> S(canonical8745,33,28)',source_prefix_sha256=sha(src),source_positions=POS,free_labels=[1,28],source_definition_count=len(EXPECTED),shared_output_witnesses=[32,33],full_filters=filters,native_parent_count=len(native),native_replay_seconds=native_seconds,consumer_rows=135,reachable_consumer_rows=135,component_rows=component_rows,reachable_total_rows=len(seen),reachable_primitives=dict(primitive),negative_controls=negative,inputs=inv,largest_input_bytes=max(v['bytes']for v in inv.values()),largest_input_terms=max(v['terms']for v in inv.values()),exact_reused_supplier_keys=sorted(reused),reused_supplier_source_definitions_checked=True,reviewer_authored_proof_dependencies=[],authorship_note='Reviewer authored the reused source intake and grammar. None of the six proof-parent certificates was authored by this reviewer.',metadata_note='G0 denotes the canonical target and ULT the intermediate source; endpoint is I(ULT,G0).',elapsed_seconds=time.monotonic()-START,scope='One exact output-P Gamma5 implication. No complete output-P/P0/U/X0, theory calibration, machine or kernel theorem. No producer checker import or proof-tree expansion.')
try:run()
except Exception as e:report.update(status='BOUNDED_REVIEW_FAILED_NOT_ACCEPTED',error=repr(e),traceback=traceback.format_exc(limit=6),elapsed_seconds=time.monotonic()-START)
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with OUT.open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k not in('inputs','component_rows','native_replay_seconds')},indent=2))
