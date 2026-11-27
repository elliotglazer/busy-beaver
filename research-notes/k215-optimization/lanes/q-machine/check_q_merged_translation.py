"""Uniform schema translation and explicit derived image of old P0."""
from pathlib import Path
import json,hashlib
import q_merged_predecessor as m
A,I,E=m.A,m.I,m.E

def instantiate(f,env):
 if isinstance(f,str):return env.get(f,f)
 return f[0],instantiate(f[1],env),instantiate(f[2],env)

def mp(major,minor):
 assert major[0]=='I' and major[1]==minor
 return major[2]

new=dict(m.axioms);old=dict(m.old.axioms)
for name,formula in old.items():
 if name!='P0':assert m.translate(formula)==new[name]
origin=A('0',A('1','0'))
ps=instantiate(new['PS'],{'a':'0'})
assert ps==E(origin,'0')
common=instantiate(new['common_origin'],{'c':origin,'a':'0','b':'0'})
intermediate=mp(common,ps);reflexivity=mp(intermediate,ps)
assert reflexivity==m.translate(old['P0'])==E('0','0')
assert m.translate(m.q.F)==m.q.F
report={'status':'PASS_UNIFORM_NONLOGICAL_SCHEMA_TRANSLATION',
        'retained_schemas_checked':len(old)-1,'goal_preserved':True,
        'old_P0_translation_proof':[{'rule':'PS','formula':ps},
            {'rule':'common_origin','formula':common},
            {'rule':'MP','major':1,'minor':0,'formula':intermediate},
            {'rule':'MP','major':2,'minor':0,'formula':reflexivity}],
        'logical_adapter':'Translate full implicational logic structurally. Recompile translated rho8 instances through the existing uniform K/S/Peirce calibration, since numerical domination is not translation-invariant.',
        'reverse_consistency_direction':'Explicit expansion of any countable Q model; documented conventionally, not a finite checker in this receipt.',
        'scope':'Uniform AST identities and an explicit four-line derived schema. Not a kernel proof of the full consistency comparison.'}
p=Path(__file__).parent;(p/'q-merged-translation-check.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='old_P0_translation_proof'}))
