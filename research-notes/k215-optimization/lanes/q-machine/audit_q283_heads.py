"""Independent Q283 schema intake and bounded head-merger obstructions.
This does not modify a candidate, run proof search, or emit a new machine.
"""
from pathlib import Path
import hashlib,json
import q_merged_predecessor as source
P=Path(__file__).parent
A=lambda x,y:('A',x,y)
E=lambda x,y:('E',x,y)
I=lambda x,y:('I',x,y)
z='0';a,b,c='a','b','c'
S=lambda x:A('1',x)
Pred=lambda x:A(z,x)
Add=lambda x,y:A(A('3',x),y)
Mul=lambda x,y:A(A('5',x),y)
F=E(S(z),z)
# This list is written independently from the old-to-new translator.
expected=[
 ('PS',E(Pred(S(a)),a)),
 ('predecessor',I(I(E(a,z),F),E(a,S(Pred(a))))),
 ('plus_zero',E(Add(a,z),a)),
 ('plus_successor',E(Add(a,S(b)),S(Add(a,b)))),
 ('times_zero',E(Mul(a,z),z)),
 ('times_successor',E(Mul(a,S(b)),Add(Mul(a,b),a))),
 ('common_origin',I(E(c,a),I(E(c,b),E(a,b)))),
 ('app_left',I(E(a,b),E(A(a,c),A(b,c)))),
 ('app_right',I(E(a,b),E(A(c,a),A(c,b)))),
]

def close_equations(equations,target):
 terms=set()
 def visit(t):
  if t in terms:return
  terms.add(t)
  if isinstance(t,tuple):visit(t[1]);visit(t[2])
 for pair in equations+[target]:
  for t in pair:visit(t)
 parent={t:t for t in terms}
 def find(t):
  while parent[t]!=t:t=parent[t]
  return t
 def union(x,y):
  x,y=find(x),find(y)
  if x==y:return False
  parent[x]=y;return True
 for x,y in equations:union(x,y)
 rounds=0
 while True:
  heads={};changed=False
  for t in terms:
   if not isinstance(t,tuple):continue
   key=find(t[1]),find(t[2])
   if key in heads:changed|=union(t,heads[key])
   else:heads[key]=t
  rounds+=1
  if not changed:break
 assert find(target[0])==find(target[1])
 return {'ground_terms':len(terms),'congruence_rounds':rounds}

def merger_cases():
 reports=[]
 def check(name,merges,extra,instances):
  sh,ah,th='s','h','t'
  def tr(t):
   if isinstance(t,str):return merges.get(t,t)
   return A(tr(t[1]),tr(t[2]))
  suc=lambda x:A(sh,x);pred=lambda x:A(z,x)
  add=lambda x,y:A(A(ah,x),y);mul=lambda x,y:A(A(th,x),y)
  schema={'PS':lambda x:(pred(suc(x)),x),
          'plus0':lambda x:(add(x,z),x),
          'plusS':lambda x,y:(add(x,suc(y)),suc(add(x,y))),
          'mul0':lambda x:(mul(x,z),z),
          'mulS':lambda x,y:(mul(x,suc(y)),add(mul(x,y),x))}
  equations=[(A(z,z),z)]+extra+[schema[tag](*args) for tag,args in instances]
  equations=[(tr(x),tr(y)) for x,y in equations];target=(tr(suc(z)),z)
  result=close_equations(equations,target)
  reports.append({'case':name,'mergers':merges,'case_equations':extra,
                  'axiom_instances':instances,'forces_S0_equals_0':True,**result})
 suc=lambda x:A('s',x);pred=lambda x:A(z,x)
 one=suc(z);two=suc(one)
 # The two branches in a conditional case are supplied by the predecessor
 # schema under F false: x=0 or x=S(P(x)).
 check('successor=zero',{'s':z},[],[])
 check('addition=zero',{'h':z},[],[('PS',[z]),('plus0',[one])])
 mul_zero_proof=[('PS',[z]),('PS',[one]),('plus0',[pred(one)]),('mulS',[z,one])]
 check('multiplication=zero',{'t':z},[],mul_zero_proof)
 check('addition=multiplication',{'t':'h'},[],[('plus0',[one]),('mul0',[one])])
 check('multiplication=successor, successor head zero',{'t':'s'},[('s',z)],[])
 check('multiplication=successor, predecessor branch',{'t':'s'},[('s',suc(pred('s')))],[('mul0',[pred('s')])])
 check('addition=successor, multiplication head zero',{'h':'s'},[('t',z)],mul_zero_proof)
 u=A('t',z)
 check('addition=successor, predecessor branch',{'h':'s'},[('t',suc(pred('t')))],
       [('plusS',[pred('t'),z]),('plusS',[pred('t'),one]),
        ('mul0',[one]),('mul0',[two]),('plus0',[u]),('plus0',[suc(u)])])
 return reports

def main():
 assert source.axioms==expected
 expected_tokens=[token for _,formula in expected for token in source.q.tokens(formula)]
 assert expected_tokens==source.tokens
 raw=source.d.flat(source.source);old=source.d.flat(source.d.base)
 body=sum((source.d.flat(source.mac[token]) for token in expected_tokens),())
 assert raw[:401]==old[:401]
 assert raw[401:401+len(body)]==body
 offset=401+len(body)
 assert raw[offset:offset+7]==old[3037:3044]
 assert raw[offset+7:offset+14]==(('CI',6),)*7
 # The remainder after the replaced first goal increment is preserved.
 assert raw[-(len(old)-3045):]==old[3045:]
 optimized=source.s.tree(json.loads((P/'q-merged-optimized.sites.json').read_text()))
 assert source.s.graph_intervals(source.s.sites(optimized))==source.s.graph_intervals(source.s.sites(source.source))
 summary=json.loads((P/'q283-summary.json').read_text())
 sha=lambda path:hashlib.sha256(path.read_bytes()).hexdigest()
 for rel,digest in summary['evidence_pins'].items():assert sha(P/rel)==digest,rel
 assert sha(P/summary['dense_table'])==summary['dense_table_sha256']
 assert sha(P/summary['native_table'])==summary['native_table_sha256']
 results=merger_cases()
 report={'status':'PASS_INDEPENDENT_TEN_FAMILY_INTAKE_AND_DIRECT_HEAD_OBSTRUCTIONS',
         'independently_written_nonlogical_schemas':len(expected),'logical_prefix_literal_unchanged':True,
         'AX_word_exact':True,'cleanup_and_goal_word_exact':True,'goal_code':7,
         'original_to_reassociated_CFG_exact':True,'all_Q283_evidence_pins_unchanged':True,
         'direct_head_pairs_excluded':6,'equational_branches_checked':results,
         'boundary':'No further direct head identification survives. This finite audit does not exclude arbitrary term-defined aliases; consistent numeral-valued head aliases do not by themselves delete any remaining family.',
         'scope':'Finite source/schema and equational-congruence checks. Conventional quotient/calibration remains in q-merged-theory.txt; no new kernel endpoint.'}
 (P/'q283-head-audit.json').write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps({k:v for k,v in report.items() if k!='equational_branches_checked'}))

if __name__=='__main__':main()
