"""Bounded paid outer-binder changes for exact canonical inputP8084."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,sys,traceback
HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory'
START=time.monotonic();MODE=sys.argv[1];assert MODE in ['first','second']
OUT=HERE/('native-input-p-outer-'+MODE+'-certificate.json');REC=HERE/(MODE+'-generation.json')
assert not OUT.exists() and not REC.exists()
prior=1.0+json.loads((HERE/'source-preflight.json').read_text())['seconds']+sum(json.loads(p.read_text())['seconds'] for p in HERE.glob('*-generation.json'))
assert prior<20
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
report={'utc':datetime.now(timezone.utc).isoformat(),'mode':MODE,'prior_bounded_seconds':prior,'generator_sha256':sha(Path(__file__))}
try:
 seed=E/'build_native_c2_gamma1_outer_alpha.py';assert sha(seed)=='b6b192d174cda3ea6e4e74155ce9ac589eaee2f1950ebe2db09f65825d615c78'
 text=seed.read_text(encoding='utf-8-sig');g={'__file__':str(seed)};exec(compile(text.split('source=load(')[0],str(seed),'exec'),g)
 g['start']=START
 oldT,oldnode=g['T'],g['node']
 def bound():assert prior+time.monotonic()-START<23,'aggregate time cap'
 def cappedT(*a):bound();return oldT(*a)
 def cappednode(*a):bound();return oldnode(*a)
 g.update(T=cappedT,node=cappednode)
 intake=K.parent.parent/'integration/q-canonical-input-p-enclosing/enclosing-input-p-intake.json'
 intake=W/'lanes/integration/q-canonical-input-p-enclosing/enclosing-input-p-intake.json'
 IPIN='26c524f2f972c11b5bf4c5863bd69750dd720f1d706d95e4e3e584d05a84bdb4';assert sha(intake)==IPIN
 data=json.loads(intake.read_bytes());assert len(data['terms'])<50000 and intake.stat().st_size<3*1048576
 x=K/'x0-full-definition-block-v1.json';XPIN='07b40d6a66748d09154a2a0b7f2dc04f113438071c86cd6a022521f86731541f';assert sha(x)==XPIN
 src=json.loads(x.read_bytes());parse=g['parse'];fv=g['fv'];sub=g['subst'];I=g['I'];Q=g['Q'];enc=g['enc'];num=g['numeral']
 P=parse(src,8084);j=9457
 for side in data['source_path_to_canonical_u']:j=src['terms'][j][side]
 assert j==9325
 U=parse(src,9325);assert U[:2]==('Q',29)
 _,b=U[2][1:];assert b[:2]==('Q',30);_,b=b[2][1:];_,b=b[1:];PinU,_=b[1:];assert PinU==P
 assert P[:2]==('Q',31)
 Pf=('Q',26,sub(P[2],31,26));dr,InnerOld=Pf[2][1:];assert InnerOld[:2]==('Q',32)
 InnerNew=('Q',27,sub(InnerOld[2],32,27));Pa=('Q',26,('I',dr,InnerNew))
 defs={'CanonicalInputP8084':P,'FirstOuterAlignedP':Pf,'BothOuterAlignedP':Pa,'SecondOuterBefore':InnerOld,'SecondOuterAfter':InnerNew}
 assert fv(P)==fv(Pf)==fv(Pa)=={1,29}
 for k,v in defs.items():assert parse(data,data['definitions'][k])==v
 A,B=(P,Pf) if MODE=='first' else (InnerOld,InnerNew)
 proof,_=g['Alpha'](A[2],A[1],B[1]);assert g['nodes'][proof][2]==I(enc(A),enc(B)) and not g['nodes'][proof][3]
 name='canonicalInputPFirstOuterAlignment' if MODE=='first' else 'canonicalInputPSecondOuterInnerAlignment'
 add=[g['export'](name,(),proof,[list(p) for p in sorted(g['required'](proof))])]
 if MODE=='second':
  inner=g['call'](name)
  under=g['implication_map'](enc(dr),enc(InnerOld),enc(dr),enc(InnerNew),g['identity'](enc(dr)),inner)
  full=g['lift'](num(26),under);assert g['nodes'][full][2]==I(enc(Pf),enc(Pa))
  add.append(g['export']('canonicalInputPSecondOuterFullAlignment',(),full,[list(p) for p in sorted(g['required'](full))]))
 cert={**g['base'],'format':'native-canonical-input-p-outer-'+MODE+'-v1','templates':g['prefix']['templates']+add,'roots':[s['name']for s in add],'definitions':{k:enc(v)for k,v in defs.items()},'parent_certificate_sha256':g['PIN'],'canonical_X0_pin':XPIN,'enclosing_intake_pin':IPIN,'source_positions':{'canonical_root':9457,'canonical_u':9325,'canonical_input_p':8084},'outer_changes':[[31,26]] if MODE=='first' else [[32,27]],'retained_domain_probes':[[26,32],[27,33]],'scope':'Only exact paid enclosing input-P binder alignment. All Well, Subset and eleven P0 clauses retained. No guard-matrix conversion, complete P, kernel or physical-machine claim.'}
 assert len(cert['terms'])<50000
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576,('artifact byte cap',len(raw))
 checker=M/'check-native-library-q218.py';assert sha(checker)=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
 body=[]
 for st in ast.parse(checker.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  body.append(st)
 env={'__file__':str(checker)};exec(compile(ast.Module(body=body,type_ignores=[]),str(checker),'exec'),env);replay=env['ns']['replay']
 done,sz,depth,ct=replay(cert);assert not ct.get('CODE_ALIAS_R00',0)
 negative=[]
 for label in ['missing actual native guard','unpaid substitution']:
  bad=copy.deepcopy(cert)
  if label=='missing actual native guard':bad['templates'][-len(add)]['disequalities'].pop(0)
  else:bad['templates'][-len(add)]['proof'][0]['rule']='SUBST'
  try:replay(bad)
  except (AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
  else:raise AssertionError('mutation accepted '+label)
 assert prior+time.monotonic()-START<25
 with OUT.open('xb')as f:f.write(raw)
 report.update(status='NATIVE_OUTER_COMPONENT_PASS_PENDING_INDEPENDENT_REVIEW',certificate=OUT.name,certificate_sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw),terms=len(cert['terms']),roots=[{'name':s['name'],'rows':len(s['proof']),'guards':len(s['disequalities'])}for s in add],negative_controls=negative,native_templates=len(done))
except (AssertionError,RecursionError,MemoryError)as err:
 report.update(status='BOUNDED_STOP_NO_PROOF',error_type=type(err).__name__,error=str(err),trace=[(t.name,t.lineno)for t in traceback.extract_tb(err.__traceback__)[-6:]],terms=len(g.get('terms',[])),nodes=len(g.get('nodes',[])),saved=OUT.exists())
report['seconds']=time.monotonic()-START
report['aggregate_bounded_seconds']=prior+report['seconds'];assert report['aggregate_bounded_seconds']<25
with REC.open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps(report,indent=2))
