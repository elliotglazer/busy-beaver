"""Independent native replay of eleven shallow clauses and their exact P0 assembly."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time
OWN=Path(__file__).resolve().parent;CHECKER=Path(__file__).resolve();START=time.monotonic()
ref=OWN/'check-shallow-p0-prefreshening-independent.py';REFPIN='d88a435033e6a0c2520259de947e63d069d1c15ecf8cdf047db143cc1f5d07bd'
assert hashlib.sha256(ref.read_bytes()).hexdigest()==REFPIN
# Use only the already independently written source/parser prefix, before any child replay.
env={'__file__':str(ref)};exec(compile(ref.read_text().split('# Compare only exact endpoints')[0],str(ref),'exec'),env)
globals().update({k:v for k,v in env.items()if k not in('__file__','__builtins__','CHECKER','OWN','START')})
START=time.monotonic();APIN='55f68595bc10c81511b7ccda05be3ac6da13b42e0946d949920a40a8a3c7d59b'
A=load(E/'native-c2-shallow-p0-linked-certificate.json',APIN)
assert hashlib.sha256((E/'native-c2-shallow-p0-linked-proof.txt').read_bytes()).hexdigest()=='6d97e57ea89fec7334cbaac00cb23430fb61062faf11e05877b898ba114fbefe'
rp=H/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(rp.read_bytes()).hexdigest()==RP
br=E/'review_native_implication_transport.py';assert hashlib.sha256(br.read_bytes()).hexdigest()=='e5c1ef4a68cd35245203af5062dd8320c0f258728b2aeda5e680889bd71e934e'
body=[]
for st in ast.parse(rp.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
r={'__file__':str(rp)};exec(compile(ast.Module(body=body,type_ignores=[]),str(rp),'exec'),r);replay=r['ns']['replay']
parents={};parentstats=[]
def native(path,pin):
 if pin in parents:return parents[pin]
 assert time.monotonic()-START<25
 c=load(path,pin);assert c['source_pin']==P['source_pin']
 assert not any(row['rule']in('HYP','SUBST','CODE_ALIAS_R00')for s in c['templates']for row in s['proof'])
 done,_,_,_=replay(c);assert len(done)==len(c['templates'])
 schemas={s['name']:{k:v for k,v in s.items()if k!='proof'}for s in c['templates']}
 out={'terms':c['terms'],'schemas':schemas,'pin':pin}
 parents[pin]=out;parentstats.append({'path':str(path.relative_to(W)),'sha256':pin,'templates':len(done),'rows':sum(len(s['proof'])for s in c['templates'])})
 return out

def apply(parent,name,args):
 s=parent['schemas'][name];assert len(args)==len(s['parameters'])and not s['guards']
 bindings=dict(zip(s['parameters'],args));ts=parent['terms']
 @lru_cache(None)
 def inst(j):
  if j in bindings:return bindings[j]
  t=ts[j]
  if t[0]=='NUM':return num(t[1])
  assert t[0]in('R','I','Q');return mk(t[0],inst(t[1]),inst(t[2]))
 for a,b in s['disequalities']:
  u,v=ct[inst(a)],ct[inst(b)];assert u[0]==v[0]=='NUM'and u[1]!=v[1]
 return inst(s['output'])

def linked(c,ps,expected):
 assert c['parent_pins']=={k:v['pin']for k,v in ps.items()}
 cm=canon(c['terms']);ds=[]
 for n,row in enumerate(c['proof']):
  if row['rule']=='CALL':f=apply(ps[row['parent']],row['export'],[cm[j]for j in row['args']])
  elif row['rule']=='MP':
   p,q=row['args'];assert 0<=p<n and 0<=q<n;t=ct[ds[p]];assert t[:2]==('I',ds[q]);f=t[2]
  else:
   assert row['rule']=='GEN';x,p=row['args'];assert 0<=p<n and ct[cm[x]][0]=='NUM';f=mk('Q',cm[x],ds[p])
  assert f==cm[row['formula']];ds.append(f)
 assert 0<=c['endpoint']<len(ds)and ds[c['endpoint']]==cm[c['output']]==expected
 return expected
ops=native(E/'native-gamma0-congruence-operations-certificate.json',A['parent_pins']['ops']['certificate_sha256'])
# The producer scripts supply filenames only. No producer proof logic is executed.
children=[];childstats=[]
for k in range(11):
 pin=A['parent_pins'][f'gamma{k}'];path=E/('native-actual-c2-p-gamma4-conversion-certificate.json'if k==4 else f'native-c2-gamma{k}-linked-certificate.json')
 expected=i(cg[k],ng[k])
 if k==4:
  p=native(path,pin['certificate_sha256']);assert apply(p,pin['export'],[])==expected;rows=None
 else:
  c=load(path,pin['certificate_sha256']);g=E/('build_native_c2_gamma6_linked_v2.py'if k==6 else f'build_native_c2_gamma{k}_linked.py')
  assert hashlib.sha256(g.read_bytes()).hexdigest()==pin['checker_source_sha256']
  specnode=next(st.value for st in ast.parse(g.read_text()).body if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='spec'for t in st.targets))
  def pathspec(n):
   if isinstance(n,ast.Constant):return n.value
   if isinstance(n,ast.Name):return {'H':E,'QDIR':QDIR}[n.id]
   if isinstance(n,ast.BinOp)and isinstance(n.op,ast.Div):return pathspec(n.left)/pathspec(n.right)
   if isinstance(n,ast.Tuple):return tuple(pathspec(x)for x in n.elts)
   assert isinstance(n,ast.Dict);return {pathspec(a):pathspec(b)for a,b in zip(n.keys,n.values)}
  specs=pathspec(specnode);ps={alias:native(path,pin)for alias,(path,pin)in specs.items()};ps['ops']=ops
  assert c['whole_witness_sha256']==OP and c['full_x0_sha256']==SP
  assert(c[f'old_gamma{k}_source_term'],c[f'actual_gamma{k}_source_term'])==(oldids[k],newids[k])
  linked(c,ps,expected);rows=len(c['proof'])
 children.append(expected);childstats.append({'index':k,'certificate_sha256':pin['certificate_sha256'],'link_rows':rows,'input_exact_common_conjunct':True,'output_exact_literal_conjunct':True})

def assembly(c):
 assert c['parent_pins']==A['parent_pins']and c['format']=='concrete-shallow-p0-eleven-conjunct-linked-v1'
 assert c['source_pins']=={'whole_witness':OP,'full_x0':SP}
 assert c['source_terms']=={'old_p':7415,'old_p0':7385,'actual_p':11490,'actual_p0':11484}
 cm=canon(c['terms']);defs=c['definitions']
 assert {k:cm[defs[k]]for k in('OldCaptureSafeP0','ActualP0')}=={'OldCaptureSafeP0':common,'ActualP0':np0}
 assert [cm[x]for x in defs['old_clauses']]==cg and [cm[x]for x in defs['actual_clauses']]==ng
 ds=[];imports=[]
 for n,row in enumerate(c['proof']):
  if row['rule']=='IMPORT_CHECKED_GAMMA':
   k=row['index'];assert type(k)is int and 0<=k<11;imports.append(k);f=children[k]
  elif row['rule']=='CALL':
   assert row['parent']=='ops';f=apply(ops,row['export'],[cm[j]for j in row['args']])
  else:
   assert row['rule']=='MP';p,q=row['args'];assert 0<=p<n and 0<=q<n;t=ct[ds[p]];assert t[:2]==('I',ds[q]);f=t[2]
  assert f==cm[row['formula']];ds.append(f)
 assert imports==list(range(11))and len(ds)==102 and c['endpoint']==101
 a,b=cg[-1],ng[-1];assert len(c['conjunction_steps'])==10
 for step,k in zip(c['conjunction_steps'],reversed(range(10))):
  a=i(i(cg[k],i(a,num(1))),num(1));b=i(i(ng[k],i(b,num(1))),num(1))
  assert step['index']==k and step['row']==20+9*(9-k)
  assert cm[step['old_conjunction']]==a and cm[step['actual_conjunction']]==b and ds[step['row']]==i(a,b)
 assert a==common and b==np0 and ds[101]==cm[c['output']]==i(common,np0)
 return ds[101]
assembly(A)
negative=[]
for mode in('child11','replace10by9','missing_import','fake_axiom','wrong_parent_pin','forwardMP','wrong_conjunction_index','wrong_conjunction_source','wrong_endpoint','raw_capture_input','wholeP_claim','reversed_output'):
 c=copy.deepcopy(A)
 if mode=='child11':c['proof'][11]['index']=11
 elif mode=='replace10by9':c['proof'][11]['index']=9
 elif mode=='missing_import':del c['proof'][11]
 elif mode=='fake_axiom':c['proof'][11]['rule']='HYP'
 elif mode=='wrong_parent_pin':c['parent_pins']['gamma10']['certificate_sha256']='0'*64
 elif mode=='forwardMP':c['proof'][13]['args'][0]=13
 elif mode=='wrong_conjunction_index':c['conjunction_steps'][0]['index']=8
 elif mode=='wrong_conjunction_source':c['conjunction_steps'][0]['old_conjunction']=c['definitions']['old_clauses'][0]
 elif mode=='wrong_endpoint':c['endpoint']=100
 else:
  pool2={tuple(t):j for j,t in enumerate(c['terms'])}
  @lru_cache(None)
  def put(j):
   t=ct[j];u=t if t[0]in('NUM','VAR')else(t[0],put(t[1]),put(t[2]))
   if u not in pool2:pool2[u]=len(c['terms']);c['terms'].append(list(u))
   return pool2[u]
  if mode=='raw_capture_input':c['definitions']['OldCaptureSafeP0']=put(naive(op0,17,24))
  else:
   f=i(op,np)if mode=='wholeP_claim'else i(np0,common);c['output']=put(f);c['proof'][101]['formula']=c['output']
 try:assembly(c)
 except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(mode)
 else:raise AssertionError(('corruption accepted',mode))
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_SHALLOW_P0_ASSEMBLY_PASS','checker_sha256':hashlib.sha256(CHECKER.read_bytes()).hexdigest(),'certificate_sha256':APIN,'source_reader_sha256':REFPIN,'native_reader_sha256':RP,'source_sha256':SP,'old_witness_sha256':OP,'source_old_P_P0':[7415,7385],'source_actual_P_P0':[11490,11484],'substitution':[17,24],'common_free_labels':sorted(fv(common)),'capture_binder_fresh':[24,101],'child_certificates':childstats,'native_parents':parentstats,'unique_native_parents':len(parentstats),'child_link_rows':sum(x['link_rows']or 0 for x in childstats),'assembly_rows':102,'conjunction_steps':10,'negative_controls':negative,'seconds':time.monotonic()-START,'scope':'Actual native parents plus eleven finite child links and exact whole capture-safe P0 assembly. No whole P/U/C2, weak-arithmetic bound or Lean kernel claim.'}
assert report['seconds']<25
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with(OWN/'shallow-p0-assembly-independent-check.json').open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k not in('native_parents','child_certificates')},indent=2))
