"""Exact enclosing input-P contravariant Well proof, with independent source recovery."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory'
OUT=HERE/'native-enclosing-input-p-well-certificate.json';REC=HERE/'generation.json'
assert not OUT.exists()and not REC.exists()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
report={'utc':datetime.now(timezone.utc).isoformat(),'producer_sha256':sha(Path(__file__))}
try:
 independent=W/'lanes/integration/q-parameter-well-review/review_parameter_well.py'
 assert sha(independent)=='fa374c55eb4831e2abda73591a2b4258336acf48903fd86930ff27a7438d853b'
 text=independent.read_text();cut='r=source_check(c);source_negatives=[]';assert text.count(cut)==1
 h={'__file__':str(independent)};exec(compile(text.split(cut)[0],str(independent),'exec'),h)
 ts=h['ts'];pair=h['pair'];num=h['num'];Q=h['quant'];I=h['imp'];sub=h['replace_free']
 P=h['new_f'][3];T=h['old_f'][3]
 assert P==h['at']('canonical',8084)and T==h['at']('fields',1842)
 v,b=pair(P,'Q');assert v==num(31);Pfirst=Q(26,sub(b,31,26))
 v,b=pair(Pfirst,'Q');assert v==num(26);d,inner=pair(b)
 v,b=pair(inner,'Q');assert v==num(32);Aligned=Q(26,I(d,Q(27,sub(b,32,27))))
 W0=h['p_parts'](Aligned)[4];W1=h['p_parts'](T)[4]
 assert W0==sub(sub(h['at']('canonical',4246),31,26),32,27)
 assert W1==h['at']('fields',307)
 assert h['free'](W0)==h['free'](W1)=={1,26,27}
 assert h['alpha_normal'](W0)==h['alpha_normal'](W1)
 # Independently parse complete Well -> Pair -> Sing/Double/Nb grammar.
 grammar=W/'lanes/integration/q-gamma0-independent-source-review/review_source.py'
 assert sha(grammar)=='8bfb95310148c5bb82571c22681b2fcb1f99619e8bbb79f6ce0263ec5fcd0cf0'
 cls=next(n for n in ast.parse(grammar.read_text()).body if isinstance(n,ast.ClassDef)and n.name=='Read')
 gram={k:h[k]for k in ['ts','num','pair','both','F']}
 exec(compile(ast.Module(body=[cls],type_ignores=[]),str(grammar),'exec'),gram)
 rd=gram['Read']();rd.well(W0,26,27);rd.well(W1,26,27)
 intake=W/'lanes/integration/q-canonical-input-p-enclosing/enclosing-input-p-intake.json'
 IPIN='26c524f2f972c11b5bf4c5863bd69750dd720f1d706d95e4e3e584d05a84bdb4'
 assert sha(intake)==IPIN and intake.stat().st_size<3*1048576
 inc=json.loads(intake.read_bytes());im=h['load_dag'](inc)
 assert im[inc['definitions']['well_contravariant_required']]==I(W1,W0)
 @lru_cache(None)
 def decode(j):
  t=ts[j]
  if j==h['F']:return('F',)
  if t[0]in('R','E'):return(t[0],ts[t[1]][1],ts[t[2]][1])
  if t[0]=='I':return('I',decode(t[1]),decode(t[2]))
  assert t[0]=='Q';return('Q',ts[t[1]][1],decode(t[2]))
 A,B=decode(W1),decode(W0)
 seed=E/'build_native_canonical_u_input_p_gamma5_outer.py'
 assert sha(seed)=='b0d0d563f1859a16d02c91278b51c6a9fdec601ad69f34e8fb83bddfc5c84fca'
 text=seed.read_text();cut='\nstart=time.monotonic();out=None;error=None';assert text.count(cut)==1
 g={'__file__':str(seed)};exec(compile(text.split(cut)[0],str(seed),'exec'),g);g['start']=START
 # Check the separately decoded inputs in the producer syntax carrier too.
 assert A==g['parse'](g['d'],307)
 assert B==g['subst'](g['subst'](g['parse'](g['x'],4246),31,26),32,27)
 oldT,oldNode=g['T'],g['node']
 def cappedT(*a):
  assert time.monotonic()-START<18 and len(g['terms'])<50000,'time/term cap'
  return oldT(*a)
 def cappedNode(*a):
  assert time.monotonic()-START<18 and len(g['nodes'])<50000,'time/node cap'
  return oldNode(*a)
 g.update(T=cappedT,node=cappedNode)
 root=g['align_one'](A,B);endpoint=g['I'](g['enc'](A),g['enc'](B))
 assert g['nodes'][root][2]==endpoint and not g['nodes'][root][3]
 name='canonicalInputPIntermediateWell307ToRetainedCanonicalWell'
 added=g['export'](name,(),root,[list(p)for p in sorted(g['required'](root))])
 expected_defs={'IntermediateWell307':g['enc'](A),'RetainedCanonicalWell':g['enc'](B),'OriginalCanonicalWell4246':g['enc'](g['parse'](g['x'],4246))}
 cert={**g['base'],'format':'native-enclosing-input-p-well-v1','templates':g['prefix']['templates']+[added],'roots':[name],'definitions':expected_defs,'parent_certificate_sha256':g['PIN'],'canonical_X0_pin':g['XPIN'],'source_U_pin':g['UPIN'],'field_intake_pin':g['DPIN'],'enclosing_intake_pin':IPIN,'source_positions':{'original_input_p':8084,'intermediate_input_p':1842,'original_well':4246,'intermediate_well':307,'outer_substitutions':[[31,26],[32,27]]},'meaning':'Exact contravariant Well leaf for enclosing input-P: intermediateWell307 implies S(S(canonicalWell4246,31,26),32,27).','scope':'Only enclosing input-P Well implication, not complete P, P0, U, X0, literal-machine or kernel theorem.'}
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(cert['terms'])<50000
 with OUT.open('xb')as f:f.write(raw)
 saved=json.loads(OUT.read_bytes())
 checker=M/'check-native-library-q218.py';assert sha(checker)=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
 body=[]
 for st in ast.parse(checker.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  body.append(st)
 env={'__file__':str(checker)};exec(compile(ast.Module(body=body,type_ignores=[]),str(checker),'exec'),env)
 replay=env['ns']['replay']
 def check(c):
  assert c['canonical_X0_pin']==g['XPIN']and c['source_U_pin']==g['UPIN']and c['field_intake_pin']==g['DPIN']and c['enclosing_intake_pin']==IPIN
  assert c['definitions']==expected_defs and c['templates'][:97]==g['prefix']['templates']and c['terms'][:len(g['prefix']['terms'])]==g['prefix']['terms']
  r=c['templates'][-1];assert c['roots']==[name]==[r['name']]
  assert not r['parameters']and not r['guards']and r['output']==endpoint
  assert all(c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]for a,b in r['disequalities'])
  return replay(c)
 tick=time.monotonic();done,sz,dep,ct=check(saved);replaytime=time.monotonic()-tick
 assert len(done)==98 and not ct.get('CODE_ALIAS_R00',0)
 negative=[]
 for label,edit in [
  ('actual native guard deletion',lambda c:c['templates'][-1]['disequalities'].pop(0)),
  ('unconditional output',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['RetainedCanonicalWell'])),
  ('changed retained source formula',lambda c:c['definitions'].__setitem__('RetainedCanonicalWell',c['definitions']['IntermediateWell307'])),
  ('raw substitution rule',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','SUBST'))]:
  bad=copy.deepcopy(saved);edit(bad)
  try:check(bad)
  except(AssertionError,KeyError,IndexError,TypeError,ValueError):negative.append(label)
  else:raise AssertionError(('corruption accepted',label))
 report.update(status='EXACT_INPUT_P_WELL_NATIVE_PASS_PENDING_INDEPENDENT_REVIEW',export=name,certificate=OUT.name,certificate_sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw),terms=len(saved['terms']),root_rows=len(added['proof']),guards=len(added['disequalities']),free_labels=[1,26,27],independent_source_reader_sha256=sha(independent),grammar_reader_sha256=sha(grammar),enclosing_intake_pin=IPIN,parent_pin=g['PIN'],source_pins={'canonical':g['XPIN'],'intermediate_U':g['UPIN'],'field_intake':g['DPIN']},native_checker_sha256=sha(checker),negative_controls=negative,replay_seconds=replaytime,seconds=time.monotonic()-START,scope=cert['scope'])
except(AssertionError,RecursionError,MemoryError)as e:
 report.update(status='BOUNDED_STOP_NOT_ACCEPTED',error_type=type(e).__name__,error=str(e),trace=[(f.name,f.lineno)for f in traceback.extract_tb(e.__traceback__)[-4:]],candidate_saved=OUT.exists(),seconds=time.monotonic()-START)
assert time.monotonic()-START<25
with REC.open('x',encoding='utf-8')as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps(report,indent=2))
