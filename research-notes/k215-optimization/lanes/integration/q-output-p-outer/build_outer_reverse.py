"""Paid reverse outer-binder alignment of canonical outputP9292."""
from pathlib import Path
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,sys,traceback
from source import read_source
HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory'
START=time.monotonic();MODE=sys.argv[1];assert MODE in ['first','second']
OUT=HERE/('native-output-p-outer-'+MODE+'-reverse-certificate.json');REC=HERE/(MODE+'-generation.json')
assert not OUT.exists() and not REC.exists()
prior=1.0+json.loads((HERE/'source-preflight.json').read_text())['seconds']+sum(json.loads(p.read_text())['seconds']for p in HERE.glob('*-generation.json'))
assert prior<20
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
report={'utc':datetime.now(timezone.utc).isoformat(),'mode':MODE,'prior_bounded_seconds':prior,'generator_sha256':sha(Path(__file__)),'source_reconstructor_sha256':sha(HERE/'source.py')}
g={}
try:
 data,names,sr=read_source()
 seed=E/'build_native_c2_gamma1_outer_alpha.py';assert sha(seed)=='b6b192d174cda3ea6e4e74155ce9ac589eaee2f1950ebe2db09f65825d615c78'
 text=seed.read_text(encoding='utf-8-sig');g={'__file__':str(seed)};exec(compile(text.split('source=load(')[0],str(seed),'exec'),g)
 g['start']=START;oldT,oldnode=g['T'],g['node']
 def bound():assert prior+time.monotonic()-START<23,'aggregate time cap'
 def cappedT(*a):bound();return oldT(*a)
 def cappednode(*a):bound();return oldnode(*a)
 g.update(T=cappedT,node=cappednode)
 parse,fv,sub,I,Q,enc,num=[g[k]for k in ['parse','fv','subst','I','Q','enc','numeral']]
 defs={k:parse(data,data['definitions'][k])for k in names}
 P=defs['CanonicalOutputP9292'];Pf=defs['CanonicalOutputPFirstAligned'];Pa=defs['CanonicalOutputPBothAligned'];InnerOld=defs['CanonicalSecondBinderBefore'];InnerNew=defs['CanonicalSecondBinderAfter']
 dr=Pf[2][1]
 assert P[:2]==('Q',33) and Pf==('Q',28,sub(P[2],33,28))
 assert InnerOld[:2]==('Q',34) and InnerNew==('Q',29,sub(InnerOld[2],34,29))
 assert Pa==('Q',28,('I',dr,InnerNew))
 assert fv(P)==fv(Pf)==fv(Pa)=={1,31}
 Original,Aligned=(P,Pf)if MODE=='first'else(InnerOld,InnerNew)
 _,proof=g['Alpha'](Original[2],Original[1],Aligned[1])
 assert g['nodes'][proof][2]==I(enc(Aligned),enc(Original)) and not g['nodes'][proof][3]
 name='canonicalOutputPFirstOuterReverse'if MODE=='first'else'canonicalOutputPSecondInnerReverse'
 add=[g['export'](name,(),proof,[list(p)for p in sorted(g['required'](proof))])]
 leaves={name:'target_outer_first_reverse'if MODE=='first'else'target_inner_second_reverse'}
 if MODE=='second':
  inner=g['call'](name)
  under=g['implication_map'](enc(dr),enc(InnerNew),enc(dr),enc(InnerOld),g['identity'](enc(dr)),inner)
  full=g['lift'](num(28),under);assert g['nodes'][full][2]==I(enc(Pa),enc(Pf))
  name2='canonicalOutputPSecondOuterReverse';add.append(g['export'](name2,(),full,[list(p)for p in sorted(g['required'](full))]));leaves[name2]='target_outer_second_reverse'
 for s in add:
  expected=parse(data,data['definitions'][leaves[s['name']]+'_required']);assert s['output']==enc(expected)
  assert not s['parameters'] and not s['guards']
  assert all(g['terms'][a][0]==g['terms'][b][0]=='NUM'and g['terms'][a][1]!=g['terms'][b][1]for a,b in s['disequalities'])
 cert={'format':'native-canonical-output-p-outer-'+MODE+'-reverse-v1','terms':g['terms'],'templates':g['prefix']['templates']+add,'source_pin':g['base']['source_pin'],'roots':[s['name']for s in add],'definitions':{k:enc(v)for k,v in defs.items()},'parent_certificate_sha256':g['PIN'],'canonical_X0_pin':sr['canonical_source_sha256'],'output_p_intake_pin':sr['intake_sha256'],'source_positions':sr['source_positions'],'manifest_leaf_exports':leaves,'actual_reverse_binder_change':[28,33]if MODE=='first'else[29,34],'staged_domains':sr['staged_domains'],'meaning':'Exact native reverse outer-binder alignment for canonical outputP9292; all formulas retain the same Well, Subset and eleven P0 clauses. First reverse restores relation binder33 from28. Second reverse restores support binder34 from29 under relation28. Retained domain probes are explicitly listed for each stage.','scope':'Only canonical output-P outer-binder reverse implications. No intermediate-output-P comparison, Well/Subset/P0 conversion, full output-P theorem, kernel or physical-machine claim.'}
 assert len(cert['terms'])<50000 and cert['templates'][:97]==g['prefix']['templates']
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576,('artifact byte cap',len(raw))
 checker=M/'check-native-library-q218.py';assert sha(checker)=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
 body=[]
 for st in ast.parse(checker.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  body.append(st)
 env={'__file__':str(checker)};exec(compile(ast.Module(body=body,type_ignores=[]),str(checker),'exec'),env);replay=env['ns']['replay']
 done,sz,depth,ct=replay(cert);assert not ct.get('CODE_ALIAS_R00',0)
 negative=[]
 for label in ['missing actual native guard','unpaid substitution','opposite direction endpoint','future MP premise']:
  bad=copy.deepcopy(cert);root=bad['templates'][-len(add)]
  if label=='missing actual native guard':root['disequalities'].pop(0)
  elif label=='unpaid substitution':root['proof'][0]['rule']='SUBST'
  elif label=='opposite direction endpoint':root['output']=I(enc(Original),enc(Aligned));bad['terms']=g['terms']
  else:
   j=next(j for j,r in enumerate(root['proof'])if r['rule']=='MP');root['proof'][j]['args'][0]=j
  try:replay(bad)
  except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
  else:raise AssertionError('mutation accepted '+label)
 assert prior+time.monotonic()-START<25
 with OUT.open('xb')as f:f.write(raw)
 report.update(status='NATIVE_OUTPUT_P_OUTER_REVERSE_PASS_PENDING_REVIEW',certificate=OUT.name,certificate_sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw),terms=len(cert['terms']),roots=[{'name':s['name'],'manifest_leaf':leaves[s['name']],'rows':len(s['proof']),'guards':len(s['disequalities'])}for s in add],negative_controls=negative,native_templates=len(done),endpoint_free_labels=[1,31],source_reconstruction_seconds=sr['seconds'])
except (AssertionError,RecursionError,MemoryError)as err:
 report.update(status='BOUNDED_STOP_NO_PROOF',error_type=type(err).__name__,error=str(err),trace=[(t.name,t.lineno)for t in traceback.extract_tb(err.__traceback__)[-6:]],terms=len(g.get('terms',[])),nodes=len(g.get('nodes',[])),saved=OUT.exists())
report['seconds']=time.monotonic()-START;report['aggregate_bounded_seconds']=prior+report['seconds'];assert report['aggregate_bounded_seconds']<25
with REC.open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps(report,indent=2))
