"""Exact output-side whole-U interfaces from pinned full U/C1 syntax."""
from pathlib import Path
from functools import lru_cache
import hashlib,json,time
HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
ENGINE=W/'lanes/integration/q-output-p0-complete/output_p0_native_linked_v1.py'
ENGINE_PIN='f26bbb3900c4d4b5985dac74a95f40c0221dd13dfb971d8c3a584ca0790bb49e'
INTAKE=W/'lanes/integration/q-whole-u-source-intake/whole-u-intake.json'
INTAKE_PIN='073b833410a8c00011cf241d7728bb6e12717a158f726bd86a2df10032349c5a'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def engine_module():
 assert sha(ENGINE)==ENGINE_PIN
 ns={'__file__':str(ENGINE),'__name__':'pinned_output_native_engine'}
 exec(compile(ENGINE.read_text(),str(ENGINE),'exec'),ns);return ns
def source(g):
 assert sha(INTAKE)==INTAKE_PIN
 intake=json.loads(INTAKE.read_bytes());ts=g['ts'];mk=g['mk'];I=g['I'];Q=g['Q'];AND=g['AND'];EX=g['EX'];free=g['free']
 @lru_cache(None)
 def read(j):
  t=intake['terms'][j]
  return mk(*t)if t[0]=='NUM'else mk(t[0],read(t[1]),read(t[2]))
 canonical=g['new'];intermediate=g['old'];old=g['of'];new=g['nf']
 assert canonical==read(intake['definitions']['CanonicalU9325'])and intermediate==read(intake['definitions']['IntermediateU'])
 j=g['at']('canonical',9457);sign=1
 for side in intake['canonical_C1_to_U_path']:
  assert ts[j][0]in('I','Q')and side in(1,2)
  if ts[j][0]=='I'and side==1:sign=-sign
  j=ts[j][side]
 assert j==canonical==g['at']('canonical',9325)and sign==1
 assert new==[g['at']('canonical',j)for j in[723,728,3209,8084,1006,1011,4246,9292,9301]]
 assert old==[g['at']('fields',j)for j in[6,12,172,1842,1845,1848,1863,2923,2951]]
 def payload(f):return AND(f[6],AND(f[7],f[8]))
 def output(f):return EX(31,AND(f[4],EX(32,AND(f[5],payload(f)))))
 def wrap(f):return Q(29,I(f[0],Q(30,I(f[1],I(f[2],I(f[3],output(f)))))))
 assert wrap(old)==intermediate and wrap(new)==canonical
 mixed=new[:4]+old[4:];hybrid=wrap(mixed)
 assert g['fields'](hybrid)==mixed and free(hybrid)==free(canonical)=={1,27}
 D=lambda r,p:Q(p,I(g['R'](1,p),g['R'](r,p)))
 assert [old[4],new[4],old[5],new[5]]==[D(31,27),D(31,32),D(32,28),D(32,33)]
 defs={'HybridCanonicalInputsIntermediateOutputs':hybrid,'CanonicalU9325':canonical,'OriginalIntermediateU':intermediate,'OldOutputPayload':payload(old),'CanonicalOutputPayload':payload(new),'OldExistentialOutput':output(old),'CanonicalExistentialOutput':output(new)}
 for k,v in zip(['CanonicalInputRowDomain','CanonicalInputSupportDomain','CanonicalInputWell','CanonicalInputP'],new[:4]):defs[k]=v
 for k,i in [('OutputRowDomain',4),('OutputSupportDomain',5),('OutputWell',6),('OutputP',7),('Union',8)]:defs['Intermediate'+k]=old[i];defs['Canonical'+k]=new[i]
 assert output(old)==read(intake['definitions']['OldExistentialOutput'])and output(new)==read(intake['definitions']['CanonicalExistentialOutput'])
 return defs,old,new,wrap
if __name__=='__main__':
 start=time.monotonic();ns=engine_module();g=ns['source_context']();defs,old,new,wrap=source(g)
 out={'status':'SOURCE_ONLY_EXACT_HYBRID_OUTPUT_STAGE','source_script_sha256':sha(Path(__file__)),'engine_sha256':ENGINE_PIN,'intake_sha256':INTAKE_PIN,'definition_names':list(defs),'free_labels':[1,27],'canonical_input_field_ids':[723,728,3209,8084],'intermediate_output_field_ids':[1845,1848,1863,2923,2951],'canonical_output_field_ids':[1006,1011,4246,9292,9301],'seconds':time.monotonic()-start}
 with(HERE/'source-preflight.json').open('x',encoding='utf-8')as f:json.dump(out,f,indent=2);f.write('\n')
 print(json.dumps(out))
