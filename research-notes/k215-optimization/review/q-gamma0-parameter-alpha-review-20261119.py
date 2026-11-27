"""Root review of saved Gamma0 parameter alpha, independent of its producer."""
from pathlib import Path
import ast,copy,hashlib,json,time
from datetime import datetime,timezone
START=time.monotonic()
W=Path(__file__).resolve().parent.parent
D=W/'lanes/integration/q-gamma0-parameter-alpha'
BASE=W/'lanes/integration/q-parameter-well-review/review_parameter_well.py'
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert digest(BASE)=='fa374c55eb4831e2abda73591a2b4258336acf48903fd86930ff27a7438d853b'
source=BASE.read_text()
cut='r=source_check(c);source_negatives=[]'
assert source.count(cut)==1
g={'__file__':str(BASE)}
exec(compile(source.split(cut)[0],str(BASE),'exec'),g)
p=D/'native-gamma0-parameter-alpha-certificate.json'
assert p.stat().st_size<3*1048576
assert digest(p)=='dcf6fb4cc1ced898f29802b4d3c0fb9eaf284bf2465341436891d66a8190af05'
q=json.loads(p.read_text())
assert len(q['terms'])<50000
A=g['cg'][0];B=g['pg'][0]
assert A!=B and g['alpha_normal'](A)==g['alpha_normal'](B)
assert g['free'](A)==g['free'](B)=={1,26}
expected={'CanonicalCommonGamma0':A,'ParameterAlignedGamma0':B,'CanonicalCommonP0':g['common'],'OriginalCanonicalP0_8078':g['cp'][-1],'CanonicalInputP8084':g['new_f'][3],'CanonicalC1U9325':g['new_u']}
name='canonicalInputPGamma0OuterParametersTo28_29'
def check(c):
 for field,key in [('source_U_pin','whole_u'),('field_intake_pin','fields'),('canonical_X0_pin','canonical'),('source_intake_pin','intake'),('parent_certificate_sha256','parent')]:
  assert c[field]==g['PINS'][key][1]
 assert c['source_pin']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 parent=g['data']['parent']
 assert len(c['templates'])==98 and c['templates'][:97]==parent['templates']
 assert c['terms'][:len(parent['terms'])]==parent['terms']
 cm=g['load_dag'](c)
 assert {k:cm[v]for k,v in c['definitions'].items()}==expected
 r=c['templates'][-1]
 assert c['roots']==[name]==[r['name']]
 assert not r['parameters'] and not r['guards']
 assert cm[r['output']]==g['imp'](A,B)
 assert len(r['disequalities'])==53
 assert all(c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]for a,b in r['disequalities'])
 assert c['source_positions']=={'original_gamma0':7146,'original_p0':8078,'original_input_p':8084,'original_u':9325,'whole_p0_substitution':[31,26],'vacuous_support_substitution':[32,27],'selected_parameter_changes':[[33,28],[34,29]]}
 return r
r=check(q)
neg=[]
for label,edit in [
 ('wrong canonical pin',lambda c:c.__setitem__('canonical_X0_pin','0'*64)),
 ('wrong selected source clause',lambda c:c['source_positions'].__setitem__('original_gamma0',7178)),
 ('unconditional conclusion',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['ParameterAlignedGamma0'])),
 ('changed parent',lambda c:c['templates'][0].__setitem__('output',c['definitions']['CanonicalCommonGamma0']))]:
 bad=copy.deepcopy(q);edit(bad)
 try:check(bad)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append(label)
 else:raise AssertionError(('source corruption accepted',label))
checker=g['PINS']['checker'][0];setup=[]
for stmt in ast.parse(checker.read_text()).body:
 if isinstance(stmt,ast.Assign)and isinstance(stmt.targets[0],ast.Tuple):break
 setup.append(stmt)
env={'__file__':str(checker)}
exec(compile(ast.Module(body=setup,type_ignores=[]),str(checker),'exec'),env)
assert time.monotonic()-START<20
t=time.monotonic();done,sz,depths,counts=env['ns']['replay'](q);elapsed=time.monotonic()-t
assert len(done)==98 and not counts.get('CODE_ALIAS_R00',0)
bad=copy.deepcopy(q);bad['templates'][-1]['disequalities'].pop(0)
try:env['ns']['replay'](bad)
except(AssertionError,KeyError,IndexError,ValueError,TypeError):neg.append('native missing required guard')
else:raise AssertionError('native guard corruption accepted')
assert time.monotonic()-START<25
out={'utc':datetime.now(timezone.utc).isoformat(),'status':'ROOT_INDEPENDENT_SOURCE_AND_NATIVE_PASS','exact_export':name,'certificate_sha256':digest(p),'reviewer_sha256':digest(Path(__file__)),'prior_independent_source_reader_sha256':digest(BASE),'source':'Full C1/U/input-P/P0 path rederived by prior independent source reader; Gamma0 selected after entire 31→26 substitution. No producer code was run.','antecedent':'Common canonical Gamma0','consequent':'Same complete Gamma0 with outer parameters 33→28, 34→29','alpha_equivalence_checked':True,'free_labels':[1,26],'parent_templates_unchanged':97,'true_literal_guards':53,'native_templates_replayed':len(done),'root_rows':len(r['proof']),'positive_replay_seconds':elapsed,'total_seconds':time.monotonic()-START,'negative_controls':neg,'scope':'Only outer parameter alignment, not the comparison with intermediate Gamma0. No complete Gamma0 clause or kernel theorem.'}
dest=Path(__file__).with_suffix('.json')
assert not dest.exists()
dest.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
print(json.dumps(out,ensure_ascii=False,indent=2))
