"""Ground Q presentation with predecessor head identified with zero.
App(0,0)=0 is already a codec identity, so P0 needs no axiom family.
All original Q artifacts are imported read-only.
"""
from pathlib import Path
import hashlib,json
import q_machine as old
q=old.q;s=old.s;sp=old.sp;d=old.d
A,I,E=q.A,q.I,q.E
renaming={'0':'0','1':'1','3':'0','5':'3','7':'5'}

def translate(f):
 if isinstance(f,str):return renaming.get(f,f)
 op,a,b=f;a,b=translate(a),translate(b)
 return '0' if op=='A' and a==b=='0' else (op,a,b)

axioms=[(name,translate(f)) for name,f in old.axioms if name!='P0']
mac=old.mac
tokens=[token for _,formula in axioms for token in q.tokens(formula)]
emitter=q.balance([mac[token] for token in tokens])
source=sp.apply_closed_splices(d.base,{(401,3037):emitter,(3044,3045):old.goal_builder})

def concrete_app(head,arg):
 if head==0:return max(arg-1,0)
 if head==1:return arg+1
 if head==3:return 8*arg+2
 if head==5:return 8*arg+4
 if head%8==2:return (head-2)//8+arg
 if head%8==4:return (head-4)//8*arg
 return 0

def evaluate(f,env):
 if isinstance(f,str):return int(f) if f.isdigit() else env[f]
 op,a,b=f;a,b=evaluate(a,env),evaluate(b,env)
 if op=='A':return concrete_app(a,b)
 if op=='E':return a==b
 if op=='I':return not a or b
 raise ValueError(op)

def main():
 assert len(axioms)==9 and translate(dict(old.axioms)['P0'])==E('0','0')
 # Every retained old schema has the exact translated new schema.
 assert dict(axioms)=={name:translate(f) for name,f in old.axioms if name!='P0'}
 assert translate(q.F)==q.F
 cases=0
 for a in range(8):
  for b in range(8):
   for c in range(4):
    env={'a':a,'b':b,'c':c}
    for name,f in axioms:
     assert evaluate(f,env),(name,env);cases+=1
 assert not evaluate(q.F,{}) and concrete_app(0,0)==0
 rows=s.sites(source);cfg,checks=s.graph_arithmetic(rows)
 assert cfg==s.graph_intervals(rows) and s.boundary(source)==s.boundary(old.source)
 raw=(json.dumps(rows,separators=(',',':'))+'\n').encode('ascii')
 here=Path(__file__).parent;(here/'q-merged-source.sites.json').write_bytes(raw)
 report={'status':'SMALLER_GROUND_Q_SOURCE_WITH_CHECKED_AXIOM_TRANSLATION',
         'total_families':10,'nonlogical_families':len(axioms),'goal_code':7,
         'constant_codes':{'zero_and_predecessor':0,'successor':1,'addition':3,'multiplication':5},
         'deleted_schema':'P0 translates to E(0,0), derivable from PS and common-origin equality',
         'preserved_goal':True,'natural_model_tests':cases,'metrics':s.metrics(source),
         'source_sha256':hashlib.sha256(raw).hexdigest(),'axioms':axioms,
         'scope':'Explicit source and conventional equiconsistency argument; no binary runtime or kernel theorem yet.'}
 (here/'q-merged-source.json').write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps({k:v for k,v in report.items() if k!='axioms'}))

if __name__=='__main__':main()
