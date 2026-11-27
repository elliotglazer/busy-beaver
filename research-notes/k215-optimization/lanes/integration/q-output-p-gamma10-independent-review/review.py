"""Independent source, native and linked audit of canonical output-P Gamma10."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
D=W/'lanes/integration/q-output-p-gamma10';OUT=HERE/'review.json';assert not OUT.exists()
PIN='ab50ebc1070193f964ab78868d22dc34b2e8b1560e445333ff4f0726dc77a644';OPS='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();report={'utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':sha(Path(__file__))}
def budget():assert time.monotonic()-START<24,'bounded Gamma10 review deadline'
def run():
 src=W/'lanes/integration/q-canonical-output-p-intake/intake.py';assert sha(src)=='309b3cc393188cd2d3c43863f15312f134a8996010a79871dff97ec7412dff2f'
 setup=[]
 for st in ast.parse(src.read_text(encoding='utf-8-sig')).body:
  if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='npool'for t in st.targets):break
  setup.append(st)
 s={'__file__':str(src)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(src),'exec'),s)
 ts=s['ts'];mk=s['mk'];num=s['num'];I=s['I'];Q=s['Q'];F=s['F'];N=s['N'];AND=s['BOTH'];sub=s['sub'];pair=s['pair'];both=s['both'];qr=s['qr'];free=s['free'];reader=s['reader'];cx=s['cx'];cf=s['cf']
 rd=s['TraceRead']();ED=lambda v,d,b:N(Q(v,N(AND(d,b))))
 G0=s['cclauses'][10];ULT=s['iclauses'][10]
 assert G0==sub(cx(9256),33,28)and ULT==cf(2887)and free(G0)==free(ULT)=={1,28}
 # Preserve the producer's historical names only after deriving their formulas.
 def rename_two_all(j,a,b,x,y):
  v,body=qr(j);assert v==a;d,rest=pair(sub(body,a,x));w,body=qr(rest);assert w==b
  return Q(x,I(d,Q(y,sub(body,b,y))))
 def rename_ex(j,a,x):
  v,body=qr(Ninverse(j));assert v==a;return N(Q(x,sub(body,a,x)))
 def Ninverse(j):u,f=pair(j);assert f==F;return u
 G1=rename_two_all(G0,35,36,30,31)
 v,b=rd.alld(G1);assert v==30;v,b=rd.alld(b);assert v==31;WA0,S0=pair(b)
 v,b=rd.alld(ULT);assert v==30;v,b=rd.alld(b);assert v==31;WA1,S3=pair(b)
 S1=rename_two_all(S0,37,38,32,33)
 v,b=rd.alld(S1);assert v==32;v,b=rd.alld(b);assert v==33;WB0,C0=pair(b)
 v,b=rd.alld(S3);assert v==32;v,b=rd.alld(b);assert v==33;WB1,C3=pair(b)
 z=rename_ex(C0,39,34);v,b=qr(Ninverse(z));assert v==34;dr,rest=both(Ninverse(b));rest=rename_ex(rest,40,35)
 C1=ED(34,dr,rest);v,b=qr(Ninverse(rest));assert v==35;ds,wf0=both(Ninverse(b));W0,F0=both(wf0)
 v,b=qr(Ninverse(C3));assert v==34;er,rest=both(Ninverse(b));v,b=qr(Ninverse(rest));assert v==35;es,wf1=both(Ninverse(b));W1,F1=both(wf1)
 C2=ED(34,er,ED(35,es,wf0))
 def alld_exact(j,a):v,b=qr(j);assert v==a;return pair(b)
 d30,b=alld_exact(G1,30);d31,b=alld_exact(b,31)
 e30,b=alld_exact(ULT,30);e31,b=alld_exact(b,31)
 d32,b=alld_exact(S1,32);d33,b=alld_exact(b,33)
 e32,b=alld_exact(S3,32);e33,b=alld_exact(b,33)
 Fa=rename_two_all(F0,41,42,36,37)
 fd36,b=alld_exact(Fa,36);fd37,B0=alld_exact(b,37)
 fe36,b=alld_exact(F1,36);fe37,B1=alld_exact(b,37)
 AO0,RH0=rd.iff(B0);AO1,RH1=rd.iff(B1);AS0,rest=both(RH0);NB0,EX0=both(rest);AS1,rest=both(RH1);NB1,EX1=both(rest)
 assert NB0==NB1;rd.nb(NB0,36,37)
 for w,r,t in[(WA0,30,31),(WA1,30,31),(WB0,32,33),(WB1,32,33),(W0,34,35),(W1,34,35)]:rd.well(w,r,t)
 for a,r in[(AO0,34),(AO1,34),(AS0,28),(AS1,28)]:rd.app(a,r,36,37)
 exists=[]
 for label,j,expected in [('canonical_aligned',EX0,43),('intermediate',EX1,38)]:
  z,b=rd.exd(j);assert z==expected;left,right=both(b);rd.app(left,30,36,z);rd.app(right,32,36,z)
  exists.append({'side':label,'shared_z':z,'first_App':[30,36,z],'second_App':[32,36,z]})
 names='G0 G1 ULT S0 S1 S3 WA0 WA1 WB0 WB1 C0 C1 C2 C3 W0 W1 F0 F1 wf0 wf1 d30 d31 d32 d33 e30 e31 e32 e33 dr ds er es Fa fd36 fd37 fe36 fe37 B0 B1 AO0 AO1 AS0 AS1 RH0 RH1 NB0 NB1 EX0 EX1'.split()
 here=locals();EXPECTED={k:here[k]for k in names}
 POS={'clause_index':10,'intermediate_gamma10':2887,'original_canonical_gamma10':9256,'intermediate_p0':2917,'canonical_p0':9286,'whole_p0_substitution':[33,28]}
 SP={'canonical_X0':'07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f','intermediate_U':'ed38b035e0b1079a1daa78d89f586a7e42985d2323c6840a77fe03febb10a4c7','field_intake':'d351c71ffa9284031520e3801c45c9e21d50dab69a8b1865bc78304cb41a3148','output_p_intake':'2be21faced617af54569fff9584de5d31241d98400f58a3d39c558d334b7f2aa'}
 endpoints={'outer':('G1','G0'),'second':('S1','S0'),'witness':('C1','C0'),'member':('Fa','F0'),'out_forward':('AO0','AO1'),'out_reverse':('AO1','AO0'),'source_forward':('AS0','AS1'),'source_reverse':('AS1','AS0'),'exists_forward':('EX0','EX1'),'exists_reverse':('EX1','EX0'),'first_well':('WA0','WA1'),'second_well':('WB0','WB1'),'output_well':('W1','W0')}
 # Reconstruct the seven shared suppliers' original Gamma8 definitions too.
 # Only the independent source part of the prior reviewer is executed.
 OLD=W/'lanes/integration/q-output-p-gamma8-independent-review/review.py'
 assert sha(OLD)=='442a19a0673b1fc68769cdc5b5fd1e51fcac8ae18437ae03ee973b234b001b74'
 om=ast.parse(OLD.read_text(encoding='utf-8-sig'));of=next(x for x in om.body if isinstance(x,ast.FunctionDef)and x.name=='run')
 ob=[]
 for st in of.body:
  if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='inv'for t in st.targets):break
  ob.append(st)
 of.body=ob+[ast.Return(value=ast.Tuple(elts=[ast.Name(id='EXPECTED',ctx=ast.Load()),ast.Name(id='POS',ctx=ast.Load())],ctx=ast.Load()))];of.name='old_gamma8_source'
 on={'W':W,'sha':sha,'ast':ast,'lru_cache':lru_cache};exec(compile(ast.fix_missing_locations(ast.Module(body=[of],type_ignores=[])),str(OLD),'exec'),on)
 # old source uses a separate pool; import its expressions by making its pool
 # and reader visible in the returned data, then canonicalize into this pool.
 of.body[-1]=ast.Return(value=ast.Tuple(elts=[ast.Name(id='EXPECTED',ctx=ast.Load()),ast.Name(id='POS',ctx=ast.Load()),ast.Name(id='ts',ctx=ast.Load())],ctx=ast.Load()))
 exec(compile(ast.fix_missing_locations(ast.Module(body=[of],type_ignores=[])),str(OLD),'exec'),on)
 oldexp,oldpos,oldts=on['old_gamma8_source']()
 @lru_cache(None)
 def old_import(j):
  t=oldts[j]
  if t[0]=='NUM':return num(t[1])
  return mk(t[0],old_import(t[1]),old_import(t[2]))
 oldexp={k:old_import(j)for k,j in oldexp.items()}
 reused={'out_forward','out_reverse','source_forward','source_reverse','first_well','second_well','output_well'}
 for key in reused:
  aa,bb=endpoints[key];assert oldexp[aa]==EXPECTED[aa]and oldexp[bb]==EXPECTED[bb]
 inv={};docs={};native={};native_seconds={};maps={}
 def load(path,pin,key):
  raw=path.read_bytes();assert len(raw)<3*1048576 and hashlib.sha256(raw).hexdigest()==pin
  c=json.loads(raw);assert len(c['terms'])<50000;docs[key]=c;maps[key]=reader(c);inv[key]={'path':str(path.relative_to(W)).replace('\\','/'),'sha256':pin,'bytes':len(raw),'terms':len(c['terms'])};return c
 c=load(D/'native-output-gamma10-complete-linked-certificate.json',PIN,'complete')
 assert set(c['parent_files'])==set(c['parent_pins'])==set(endpoints)|{'domain','ops'}
 for key,path in c['parent_files'].items():
  p=(W/path).resolve();assert p.is_relative_to(W.resolve());load(p,c['parent_pins'][key],key)
 assert c['parent_pins']['ops']==OPS
 def source_check(q):
  at=reader(q);assert q['format']=='complete-canonical-output-p-gamma10-linked-v1'and q['export']=='intermediateOutputPGamma10ToCanonical'
  assert q['source_pins']==SP and q['source_positions']==POS
  assert {k:at(v)for k,v in q['definitions'].items()}==EXPECTED
  assert at(q['output'])==I(ULT,G0)and len(q['proof'])==315 and q['endpoint']==314
 source_check(c)
 for key,(a,b)in endpoints.items():
  q=docs[key];at=maps[key];root=q['templates'][-1]
  assert q['templates'][:97]==docs['ops']['templates']and q['terms'][:len(docs['ops']['terms'])]==docs['ops']['terms']
  assert q['source_positions']==(oldpos if key in reused else POS)and q['component_endpoints']==[a,b]
  for field,pin in [('canonical_X0_pin',SP['canonical_X0']),('source_U_pin',SP['intermediate_U']),('field_intake_pin',SP['field_intake']),('output_p_intake_pin',SP['output_p_intake']),('parent_certificate_sha256',OPS)]:assert q[field]==pin
  assert {k:at(v)for k,v in q['definitions'].items()}==(oldexp if key in reused else EXPECTED)
  assert q['roots']==[root['name']]==[('outputPGamma8_'if key in reused else'outputPGamma10_')+key]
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
 assert sum(key=='complete'for key,name,j in seen)==315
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
 reject('wrong original source clause',lambda:source_bad(lambda q:q['source_positions'].__setitem__('original_canonical_gamma10',9094)))
 reject('missing diagonal condition',lambda:source_bad(lambda q:q['definitions'].__setitem__('NB0',q['definitions']['EX0'])))
 reject('second Well replaced by first Well',lambda:source_bad(lambda q:q['definitions'].__setitem__('WB1',q['definitions']['WA1'])))
 reject('wrong shared existential body',lambda:source_bad(lambda q:q['definitions'].__setitem__('EX1',q['definitions']['AS1'])))
 reject('canonical target alone as theorem',lambda:source_bad(lambda q:q.__setitem__('output',q['definitions']['G0'])))
 reject('unproved native export',lambda:linked_bad(lambda q:q['proof'][0].__setitem__('export','unproved')))
 reject('unsupported import axiom',lambda:linked_bad(lambda q:q['proof'][0].__setitem__('rule','IMPORT_COMPONENT')))
 reject('future MP premise',lambda:linked_bad(lambda q:next(r for r in q['proof']if r['rule']=='MP')['args'].__setitem__(0,len(q['proof']))))
 reject('future GEN premise',lambda:linked_bad(lambda q:next(r for r in q['proof']if r['rule']=='GEN')['args'].__setitem__(1,len(q['proof']))))
 # A real same-witness error in the existential formula must fail full App grammar.
 def wrong_witness():
  z,b=rd.exd(EX1);a,bb=both(b);rd.app(a,30,36,z);rd.app(bb,32,36,z+1)
 reject('different z used in second App',wrong_witness)
 def wrong_edge_direction():
  z,b=rd.exd(EX1);a,bb=both(b);rd.app(bb,32,z,37)
 reject('Gamma8 edge argument order substituted',wrong_edge_direction)
 def wrong_first_app_diagonal():
  z,b=rd.exd(EX1);a,bb=both(b);rd.app(a,30,z,z)
 reject('Gamma9 diagonal first App substituted',wrong_first_app_diagonal)
 for key in endpoints:
  q=copy.deepcopy(docs[key]);assert q['templates'][-1]['disequalities'];q['templates'][-1]['disequalities'].pop(0)
  reject(key+' required native guard deleted',lambda q=q:replay(q))
 budget()
 report.update(status='INDEPENDENT_OUTPUT_P_GAMMA10_SOURCE_NATIVE_AND_CONSUMPTION_PASS',certificate_sha256=PIN,export=c['export'],source_direction='intermediate2887 -> S(canonical9256,33,28)',source_prefix_sha256=sha(src),source_positions=POS,free_labels=[1,28],source_definition_count=len(EXPECTED),shared_output_witnesses=[34,35],shared_inner_existentials=exists,native_parent_count=len(native),native_replay_seconds=native_seconds,consumer_rows=315,reachable_consumer_rows=315,component_rows=component_rows,reachable_total_rows=len(seen),reachable_primitives=dict(primitive),negative_controls=negative,inputs=inv,largest_input_bytes=max(v['bytes']for v in inv.values()),largest_input_terms=max(v['terms']for v in inv.values()),exact_reused_supplier_keys=sorted(reused),reused_supplier_source_definitions_checked=True,reviewer_authored_proof_dependencies=[],authorship_note='Reviewer authored the reused source intake and grammar. None of the fifteen proof-parent certificates was authored by this reviewer.',metadata_note='G0 denotes the canonical target and ULT the intermediate source. Checked endpoint is I(ULT,G0); historical variable names are not directions.',elapsed_seconds=time.monotonic()-START,scope='One exact output-P Gamma10 implication. No complete output-P/P0/U/X0, theory calibration, machine or kernel theorem. No producer checker import or proof-tree expansion.')
try:run()
except Exception as e:report.update(status='BOUNDED_REVIEW_FAILED_NOT_ACCEPTED',error=repr(e),traceback=traceback.format_exc(limit=6),elapsed_seconds=time.monotonic()-START)
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with OUT.open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k not in('inputs','component_rows','native_replay_seconds')},indent=2))
