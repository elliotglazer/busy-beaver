"""Independent source contracts for old-output Gamma0/1 inner support changes only."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,copy,hashlib,json,time,traceback
START=time.monotonic();HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
report={'utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':sha(Path(__file__))}
def run():
 src=W/'lanes/integration/q-old-output-pt-source-review/review_source_v2.py'
 assert sha(src)=='9d15f4b84a42a033834fb01e20d41af8c19727c4ac7b36486938ae5b71845a1c'
 setup=[]
 for st in ast.parse(src.read_text()).body:
  if isinstance(st,ast.Assign)and any(isinstance(x,ast.Name)and x.id=='roots'for x in st.targets):break
  setup.append(st)
 g={'__file__':str(src)};exec(compile(ast.Module(body=setup,type_ignores=[]),str(src),'exec'),g)
 # The reviewed setup follows actual C1/C2 witness roots and specialization,
 # then expands all eleven Gamma formulas. No producer proof helpers are used.
 t=g['t'];I=g['I'];Q=g['Q'];EX=g['EX'];AND=g['AND'];NEG=g['NEG'];IFF=g['IFF'];APP=g['APP'];WELL=g['WELL'];D=g['D'];AD=g['AD'];ED=g['ED'];alld=g['alld'];exd=g['exd'];ex=g['ex'];im=g['im'];both=g['both'];sub=g['sub'];fv=g['fv'];labels=g['labels'];ca=g['ca'];cb=g['cb']
 expected={};contracts=[];negative=[]
 def equal(a,b):assert a==b
 def reject(name,fn):
  try:fn()
  except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
  else:raise AssertionError('source corruption accepted '+name)
 for k in(0,1):
  _,da,j=alld(ca[k],20);_,ds,j=alld(j,12);parameter_well,packet=im(j)
  assert da==D(20)and ds==D(12)and parameter_well==WELL(20,12)
  _,dr,source=exd(packet,27);assert dr==D(27)
  _,old_domain,payload=exd(source,28);old_well,fil=both(payload)
  tail=APP(20,6,7);tail=NEG(tail)if k else tail
  exact_filter=AD(6,AD(7,IFF(APP(27,6,7),AND(APP(17,6,7),tail))))
  assert fil==exact_filter and old_domain==D(28)and old_well==WELL(27,28)
  _,source_body=ex(source);assert 23 not in labels(source_body)
  target_body=sub(source_body,28,23);target=EX(23,target_body)
  assert source==ED(28,AND(WELL(27,28),fil))and target==ED(23,AND(WELL(27,23),fil))
  assert sub(target_body,23,28)==source_body and sub(fil,28,23)==fil
  assert fv(source)==fv(target)==fv(fil)=={1,17,20,27}
  # Confirm the context against the actual specialized C2 clause. The later
  # binder changes below are source equalities, not paid proof steps here.
  half=ED(27,target);_,body27=ex(half);assert 22 not in labels(body27)
  row_aligned=EX(22,sub(body27,27,22))
  support_old=AD(12,I(parameter_well,row_aligned));_,body12=g['q'](support_old);assert 21 not in labels(body12)
  support_aligned=Q(21,sub(body12,12,21));outer=AD(20,support_aligned)
  _,body20=g['q'](outer);assert 12 not in labels(body20)
  assert Q(12,sub(body20,20,12))==cb[k]
  target_clause=cb[k];_,_,j=alld(target_clause,12);_,_,j=alld(j,21);target_parameter_well,target_packet=im(j)
  assert target_parameter_well==WELL(12,21)
  _,_,j=exd(target_packet,22);_,_,j=exd(j,23);tw,tf=both(j);assert tw==WELL(22,23)
  tt=APP(12,6,7);tt=NEG(tt)if k else tt
  assert tf==AD(6,AD(7,IFF(APP(22,6,7),AND(APP(17,6,7),tt))))
  roots={'FullSourceClause':ca[k],'FullSpecializedTargetClause':cb[k],'ParameterWellRetained':parameter_well,'OutputRowDomainRetained':dr,'Source':source,'Target':target,'RequiredArrow':I(source,target),'FilterFixed':fil,'SourceDomain':old_domain,'TargetDomain':D(23),'SourceWell':old_well,'TargetWell':WELL(27,23),'SourceExistentialBody':source_body,'TargetExistentialBody':target_body}
  expected.update({f'Gamma{k}'+name:j for name,j in roots.items()})
  contracts.append({'index':k,'raw_C1_clause':[6617,6649][k],'specialized_C2_clause':[297,329][k],'support_change':[28,23],'free_labels':[1,17,20,27],'source_body_labels':sorted(labels(source_body)),'target23_absent_from_source_body':True,'filter_polarity':'negative parameter App'if k else'positive parameter App','domain_probe':2,'neighborhood_probe':100,'App_pair_witness':5,'pair_components':[8,9],'membership_binder':10,'members':[6,7],'parameter_context':[20,12],'output_row_fixed':27,'ambient_filter_row':17,'later_source_only_binder_checks':[[27,22],[12,21],[20,12]],'no_native_proof_claim':True})
  reject(f'Gamma{k} arrow reversed',lambda:equal(I(target,source),I(source,target)))
  reject(f'Gamma{k} output domain removed',lambda:equal(source,EX(28,AND(old_well,fil))))
  reject(f'Gamma{k} output Well removed',lambda:equal(source,ED(28,fil)))
  reject(f'Gamma{k} target domain removed',lambda:equal(target,EX(23,AND(WELL(27,23),fil))))
  reject(f'Gamma{k} ambient App17 removed',lambda:equal(fil,AD(6,AD(7,IFF(APP(27,6,7),tail)))))
  reject(f'Gamma{k} ambient App17 replaced by output row',lambda:equal(fil,AD(6,AD(7,IFF(APP(27,6,7),AND(APP(27,6,7),tail))))))
  wrongtail=APP(20,6,7)if k else NEG(APP(20,6,7))
  reject(f'Gamma{k} parameter polarity reversed',lambda:equal(fil,AD(6,AD(7,IFF(APP(27,6,7),AND(APP(17,6,7),wrongtail))))))
  reject(f'Gamma{k} support renamed to output row',lambda:equal(target,EX(27,sub(source_body,28,27))))
 assert expected['Gamma0FilterFixed']!=expected['Gamma1FilterFixed']
 prior=W/'lanes/integration/q-old-output-pt-source-review/required-formulas.json';assert sha(prior)=='31f0e9daef2cb95590c6ba9259dd550bb272b8bd023bf28428ee2e7a46145168'
 pd=json.loads(prior.read_text());pr=g['reader'](pd)
 for name in('Source','Target','RequiredArrow'):assert pr(pd['roots']['Gamma0Stage1'+name])==expected['Gamma0'+name]
 terms=[];memo={}
 def put(j):
  if j in memo:return memo[j]
  row=t[j];z=list(row)if row[0]=='NUM'else[row[0],put(row[1]),put(row[2])];memo[j]=len(terms);terms.append(z);return memo[j]
 roots={k:put(j)for k,j in expected.items()}
 payload={'format':'independent-old-output-gamma01-support-contracts-v1','terms':terms,'roots':roots,'contracts':contracts,'source_reader_sha256':sha(src),'source_inputs':g['inputs'],'scope':'Exact source obligations only, not native proofs or complete Gamma/P/U claims.'}
 raw=(json.dumps(payload,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576 and len(terms)<50000
 with(HERE/'source-contracts.json').open('xb')as f:f.write(raw)
 assert time.monotonic()-START<24.5
 report.update(status='INDEPENDENT_OLD_OUTPUT_GAMMA01_SUPPORT_SOURCE_CONTRACTS_PASS',source_reader_sha256=sha(src),contracts_sha256=hashlib.sha256(raw).hexdigest(),contracts_bytes=len(raw),contracts_terms=len(terms),raw_ancestry={'C1':'sole coordinate root -> consequent -> Exists27/28 typed payload -> U18676 -> outputPT7457 -> P0_7385 -> clauses6617/6649','C2':'sole coordinate root Exists22/23 -> U18676 -> capture-safe S(22,27) in specialization output antecedent4047 -> outputPT1111 -> P0_1065 -> clauses297/329'},contracts=contracts,negative_controls=negative,native_replays=0,elapsed_seconds=time.monotonic()-START,scope=payload['scope'])
try:run()
except Exception as e:report.update(status='BOUNDED_SOURCE_CONTRACTS_FAILED',error=repr(e),traceback=traceback.format_exc(limit=8),elapsed_seconds=time.monotonic()-START)
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576
with(HERE/'source-review.json').open('xb')as f:f.write(raw)
print(json.dumps({k:v for k,v in report.items()if k not in('contracts','raw_ancestry')},indent=2))
