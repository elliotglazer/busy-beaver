"""Price the coherent addition-head2/multiplication-head3 Q layout."""
from pathlib import Path
from math import isqrt
import hashlib,json
import q_merged_predecessor as previous
q=previous.q;s=previous.s;sp=previous.sp;d=previous.d
A,I,E=q.A,q.I,q.E

def rename(f):
 if isinstance(f,str):return {'3':'2','5':'3'}.get(f,f)
 return f[0],rename(f[1]),rename(f[2])

def semantic_translation(f):
 if isinstance(f,str):return A('1','0') if f=='3' else '3' if f=='5' else f
 return f[0],semantic_translation(f[1]),semantic_translation(f[2])

def expand_alias(f):
 if isinstance(f,str):return A('1','0') if f=='2' else f
 return f[0],expand_alias(f[1]),expand_alias(f[2])

axioms=[(name,rename(f)) for name,f in previous.axioms]
mac=dict(previous.mac);mac['2']=sp.serial([d.mac['Z'],('CI',1),('CI',1)])
tokens=[t for _,f in axioms for t in q.tokens(f)]
emitter=q.balance([mac[t] for t in tokens])
source=sp.apply_closed_splices(d.base,{(401,3037):emitter,(3044,3045):previous.old.goal_builder})

def app(head,arg):
 if head==0:return max(arg-1,0)
 if head==2:return arg+1
 if head==1:return 8*arg+4
 if head==3:return 8*arg+6
 if head%8==4:return (head-4)//8+arg
 if head%8==6:return (head-6)//8*arg
 return 0

def unpair(n):
 w=(isqrt(8*n+1)-1)//2;y=n-w*(w+1)//2
 return w-y,y

def term_literal(code):
 if code==0:return 0
 if code%2:return {1:2,3:3}.get(code,0)
 x,y=unpair(code//2)
 return app(term_literal(x),term_literal(y))

def evaluate(f,env):
 if isinstance(f,str):return term_literal(int(f)) if f.isdigit() else env[f]
 op,x,y=f;x,y=evaluate(x,env),evaluate(y,env)
 return app(x,y) if op=='A' else x==y if op=='E' else not x or y

def main():
 assert len(axioms)==9
 for (_,old),(_,new) in zip(previous.axioms,axioms):assert semantic_translation(old)==expand_alias(new)
 assert semantic_translation(q.F)==q.F
 assert term_literal(1)==2 and term_literal(2)==1 and term_literal(3)==3
 cases=0
 for a in range(8):
  for b in range(8):
   for c in range(4):
    for name,f in axioms:
     assert evaluate(f,{'a':a,'b':b,'c':c}),(name,a,b,c);cases+=1
 assert not evaluate(q.F,{})
 rows=s.sites(source);assert s.graph_arithmetic(rows)[0]==s.graph_intervals(rows)
 raw=(json.dumps(rows,separators=(',',':'))+'\n').encode('ascii');p=Path(__file__).parent
 (p/'q-alias2-source.sites.json').write_bytes(raw)
 report={'status':'COHERENT_ALIAS2_SOURCE_READY_FOR_MEASUREMENT','families':10,'natural_model_tests':cases,
         'uniform_translated_schemas':9,'goal_code':7,'head_codes':{'zero_and_predecessor':0,'successor':1,'addition':2,'multiplication':3},
         'head_values_in_test_model':{'successor_operator':2,'addition_operator':1,'multiplication_operator':3},
         'metrics':s.metrics(source),'source_sha256':hashlib.sha256(raw).hexdigest()}
 (p/'q-alias2-source.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))

if __name__=='__main__':main()
