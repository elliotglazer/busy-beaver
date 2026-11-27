"""Exact deeper-scope reverse Gamma5 child for U's universal P guard."""
from pathlib import Path
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent;seed=H/'build_native_actual_c2_u_output_app.py'
assert hashlib.sha256(seed.read_bytes()).hexdigest()=='36d861688dfbb79dbc1dce25c95ae5081e603d791bb17da829d963d0ea9c7bf7'
setup=[]
for st in ast.parse(seed.read_text()).body:
 if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='source'for t in st.targets):break
 setup.append(st)
exec(compile(ast.Module(body=setup,type_ignores=[]),str(seed),'exec'),globals())
# Both budgets are the explicitly authorized50k authoring bounds.
def T(k,*a):
 z=(k,*a)
 if z not in ix:assert len(terms)<50000,'term cap';ix[z]=len(terms);terms.append(list(z))
 return ix[z]
def node(k,args,form,hyps=()):
 z=(k,tuple(args),form)
 if z not in ni:assert len(nodes)<50000,'node cap';ni[z]=len(nodes);nodes.append((k,tuple(args),form,frozenset(hyps)))
 return ni[z]
ELANE=W/'lanes/equality-seed/full-q-n-calculus';alignfile=ELANE/'build_native_actual_c2_p_gamma4_conversion.py';assert hashlib.sha256(alignfile.read_bytes()).hexdigest()=='f4f739493f13d801d59b6a922c8dcdafcd8138c14585a4f42ec585618e1ab21f'
exec(compile(ast.Module(body=[s for s in ast.parse(alignfile.read_text()).body if isinstance(s,ast.FunctionDef)and s.name=='align_one'],type_ignores=[]),str(alignfile),'exec'),globals())
source=load('source');old=load('old');start=time.monotonic();steps=Counter()
def pfields(c,root):
 ts=c['terms'];ff=next(i for i,t in enumerate(ts)if t==['NUM',1])
 def imp(i):assert ts[i][0]=='I';return ts[i][1:]
 def both(i):p,f=imp(i);assert f==ff;a,n=imp(p);b,f=imp(n);assert f==ff;return a,b
 j=root;labels=[];ds=[]
 for _ in range(2):
  q=ts[j];assert q[0]=='Q';labels.append(ts[q[1]][1]);d,j=imp(q[2]);ds.append(d)
 well,j=imp(j);sub,p0=imp(j);gs=[];j=p0
 for _ in range(10):g,j=both(j);gs.append(g)
 gs.append(j);return {'P':root,'labels':labels,'domains':ds,'Well':well,'Subset':sub,'P0':p0,'Gamma':gs}
np=pfields(source,12236);op=pfields(old,7436)
assert np['labels']==[26,27]and np['P0']==12230 and np['Gamma'][5]==11828
assert op['labels']==[17,20]and op['P0']==7385 and op['Gamma'][5]==6875
# Recover PS as an actual antecedent of literal U13199, not only a P lookup.
ts=source['terms'];j=13199
for v in(24,25):
 q=ts[j];assert q[0]=='Q'and ts[q[1]]==['NUM',v];j=ts[q[2]][2]
assert ts[j][0]=='I';j=ts[j][2];assert ts[j][0]=='I'and ts[j][1]==12236
A=subst(parse(old,6875),17,26);B=parse(source,11828);assert fv(A)==fv(B)=={1,26}
# The selected old child must also be the actual sixth conjunct of the FULL
# capture-safe old P0 renaming. Other clauses may freshen their private binders.
p0renamed=subst(parse(old,7385),17,26)
def both_ast(a):
 assert a[0]=='I'and a[2]==('F',);p=a[1];assert p[0]=='I';n=p[2];assert n[0]=='I'and n[2]==('F',);return p[1],n[1]
j=p0renamed
for _ in range(5):_,j=both_ast(j)
assert both_ast(j)[0]==A
try:
 proof=align_one(B,A);assert nodes[proof][2]==I(enc(B),enc(A))
 sc=export('actualUPSourceGamma5ToAlignedOldGamma5',(),proof,[list(p)for p in sorted(required(proof))]);assert all(terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]for a,b in sc['disequalities'])
 cert={**base,'format':'native-u-ps-deeper-gamma5-reverse-v1','templates':prefix['templates']+[sc],'roots':[sc['name']],'parent_certificate_sha256':INPUTS['parent'][1],'old_witness_sha256':INPUTS['old'][1],'definition_source_sha256':INPUTS['source'][1],'actual_U_source_term':13199,'actual_PS_source_term':12236,'actual_P0_source_term':12230,'actual_Gamma5_source_term':11828,'old_P_source_term':7436,'old_P0_source_term':7385,'old_Gamma5_source_term':6875,'definitions':{'ActualUPSourceGamma5':enc(B),'AlignedOldGamma5At26':enc(A)},'meaning':'Closed reverse native conversion of the exact Gamma5 in U universal PS12236 at free relation26, to the sixth oldP0 clause after capture-safe17->26 alignment. No whole P or U implication, P-binder alpha, or unchecked substitution rule.'}
 rp=INPUTS['reader'][0];rb=[]
 for st in ast.parse(rp.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  rb.append(st)
 env={'__file__':str(rp)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];done,sizes,depths,counts=replay(cert);assert len(done)==98 and not counts.get('CODE_ALIAS_R00',0)
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576,('artifact cap',len(raw))
 negative=[]
 for mode in('forward_endpoint','false_endpoint','HYP','self_MP','bad_GEN','guard_first','guard_middle','guard_last','wrong_probe_CALL'):
  assert time.monotonic()-start<25;c=copy.deepcopy(cert);z=c['templates'][-1]
  if mode=='forward_endpoint':z['output']=I(enc(A),enc(B))
  elif mode=='false_endpoint':z['output']=F
  elif mode=='HYP':z['proof'][0]['rule']='HYP'
  elif mode=='self_MP':
   i,r=next((i,r)for i,r in enumerate(z['proof'])if r['rule']=='MP');r['args'][0]=i
  elif mode=='bad_GEN':next(r for r in z['proof']if r['rule']=='GEN')['args'][0]=numeral(26)
  elif mode.startswith('guard_'):
   i={'guard_first':0,'guard_middle':len(z['disequalities'])//2,'guard_last':len(z['disequalities'])-1}[mode];del z['disequalities'][i]
  else:
   r=next(r for r in z['proof']if r['rule']=='CALL'and r['args'][0]=='neighborhoodProbe4096To100');r['args'][0]='neighborhoodProbe100To4096'
  try:replay(c)
  except(AssertionError,KeyError,IndexError):negative.append(mode)
  else:raise AssertionError(('accepted negative',mode))
 assert time.monotonic()-start<25
 with(H/'native-u-ps-gamma5-reverse-certificate.json').open('xb')as f:f.write(raw)
 report={'status':'DEEPER_U_PS_GAMMA5_REVERSE_NATIVE_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'root_rows':len(sc['proof']),'root_guards':len(sc['disequalities']),'tree_nodes':sizes[sc['name']],'tree_depth':depths[sc['name']],'negative_controls':negative,'source_actual_PS':np,'source_old_P':op}
except(AssertionError,RecursionError)as ex:
 report={'status':'BOUNDED_STOP_NO_REVERSE_GAMMA5_CERTIFICATE','error':str(ex),'error_type':type(ex).__name__}
report.update({'seconds':time.monotonic()-start,'terms':len(terms),'nodes':len(nodes),'align_steps':dict(steps),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()})
with(H/'native-u-ps-gamma5-reverse-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))

