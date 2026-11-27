"""Complete Q contradiction-search register source, reusing C0's driver.
This emits a source tree and independently resolved register CFG, not yet a TM.
"""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import json
import c0_driver as d
q=d.q;s=q.s;sp=q.sp
A,I,E=q.A,q.I,q.E
a,b,c=q.a,q.b,q.c
# The C0 driver first emits its numerically restricted classical rho8 row.
# All following schemas use only three arbitrary parameters.
axioms=q.axioms[:8]+[
 ('app_left',I(E(a,b),E(A(a,c),A(b,c)))),
 ('app_right',I(E(a,b),E(A(c,a),A(c,b)))),
]
mac={k:d.mac[k] for k in ('a','b','c')}
mac['I']=mac['A']=d.mac['I'];mac['E']=(mac['I'],('CI',1))
for n in (0,1,3,5,7):mac[str(n)]=sp.serial([d.mac['Z']]+[('CI',1)]*n)
tokens=[t for _,f in axioms for t in q.tokens(f)]
emitter=q.balance([mac[t] for t in tokens])
assert s.boundary(emitter)==(0,0,False)
# The first C0 rho8 is unchanged. Its nested read timing retains u before a=u+delta.
goal_builder=q.balance([('CI',6)]*3)
source=sp.apply_closed_splices(d.base,{(401,3037):emitter,(3044,3045):goal_builder})

def main():
 rows=s.sites(source);cfg,checks=s.graph_arithmetic(rows)
 assert cfg==s.graph_intervals(rows)
 raw=(json.dumps(rows,separators=(',',':'))+'\n').encode('ascii')
 cg=(json.dumps(cfg,separators=(',',':'))+'\n').encode('ascii')
 baseline_rows=s.sites(d.base)
 # The primitive words outside the two exact intervals remain literally equal.
 old_word=d.flat(d.base);new_word=d.flat(source)
 assert new_word[:401]==old_word[:401]
 assert new_word[401+len(d.flat(emitter)):401+len(d.flat(emitter))+7]==old_word[3037:3044]
 assert new_word[-(len(old_word)-3045):]==old_word[3045:]
 all_forms=[q.axioms[-1]]+axioms
 occurrence=[x for _,f in all_forms for x in q.subs(f)]
 report=dict(status='COMPLETE_REGISTER_SOURCE_NOT_YET_BINARY_TM',
 source_sha256=sha256(raw).hexdigest(),cfg_sha256=sha256(cg).hexdigest(),
 source_metrics=s.metrics(source),source_boundary=s.boundary(source),
 emitter_metrics=s.metrics(emitter),baseline_metrics=s.metrics(d.base),
 source_primitives=len(rows),independent_control_flow_checks=checks,
 axiom_families=len(all_forms),goal_code=7,
 expanded_formula_constructors=dict(Counter(x[0] for x in occurrence if not isinstance(x,str))),
 exact_preserved_intervals=[[0,401],[3037,3044],[3045,len(old_word)]],
 changed_intervals=[[401,3037],[3044,3045]],
 nonlogical_schemas=axioms,
 remaining=['Confirm C0 restricted rho8 certificate applies to current all-code decoding',
 'Universal semantic proof for new AX emitter and exact source binding',
 'Compile binary table and prove its runtime and blank admission for this source',
 'Formalized Robinson-Q consistency comparison'])
 here=Path(__file__).parent
 (here/'q-machine.sites.json').write_bytes(raw)
 (here/'q-machine-cfg.json').write_bytes(cg)
 (here/'q-machine-build.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
 print(json.dumps({k:report[k] for k in ['status','source_metrics','emitter_metrics','baseline_metrics','axiom_families','goal_code','source_sha256']}))
if __name__=='__main__':main()

