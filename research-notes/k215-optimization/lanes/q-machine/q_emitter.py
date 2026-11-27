"""Ground applicative Robinson-Q axiom emitter, first bounded prototype.
Not a complete TM. Does not numerically evaluate deeply nested axiom codes.
"""
from pathlib import Path
from collections import Counter
import sys,json
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'formula-encoding'))
import encoding_experiment as e
s=e.s;sp=e.sp
A=lambda a,b:('A',a,b)
I=lambda a,b:('I',a,b)
E=lambda a,b:('E',a,b)
zero='0';suc='1';pre='3';add='5';mul='7'
S=lambda a:A(suc,a)
P=lambda a:A(pre,a)
Plus=lambda a,b:A(A(add,a),b)
Times=lambda a,b:A(A(mul,a),b)
a,b,c,u='a','b','c','u'
F=E(S(zero),zero)
axioms=[
 ('PS',E(P(S(a)),a)),
 ('P0',E(P(zero),zero)),
 ('predecessor',I(I(E(a,zero),F),E(a,S(P(a))))),
 ('plus_zero',E(Plus(a,zero),a)),
 ('plus_successor',E(Plus(a,S(b)),S(Plus(a,b)))),
 ('times_zero',E(Times(a,zero),zero)),
 ('times_successor',E(Times(a,S(b)),Plus(Times(a,b),a))),
 ('common_origin',I(E(c,a),I(E(c,b),E(a,b)))),
 ('app_congruence',I(E(a,b),I(E(c,u),E(A(a,c),A(b,u))))),
 ('rho8',I(I(I(c,u),a),I(I(a,c),I(b,c)))),
]
inc=('CI',1)
four=((inc,inc),(inc,inc));two=(inc,inc)
replaced=0

def shorten(t):
 global replaced
 if t==four:replaced+=1;return two
 if s.leaf(t):return t
 return tuple(shorten(z) for z in t)

pair2=shorten(e.mac['I']);assert replaced==1

def rename(t,old,new):
 if s.leaf(t):
  op,arg=t
  return (op,new if op in ('CI','CD') and arg==old else arg)
 return tuple(rename(z,old,new) for z in t)

mac={k:e.mac[k] for k in ('a','b','c')}
mac['u']=rename(e.mac['c'],3,8)
for n in (0,1,3,5,7):
 mac[str(n)]=e.mac['Z'] if n==0 else sp.serial([e.mac['Z']]+[inc]*n)
mac['I']=pair2;mac['A']=pair2;mac['E']=(pair2,inc)

def tokens(t):return [t] if isinstance(t,str) else tokens(t[1])+tokens(t[2])+[t[0]]
def balance(xs):
 assert xs
 if len(xs)==1:return xs[0]
 k=len(xs)//2
 return balance(xs[:k]),balance(xs[k:])
def subs(t):
 yield t
 if not isinstance(t,str):
  yield from subs(t[1]);yield from subs(t[2])

if __name__=='__main__':
 programs={name:balance([mac[t] for t in tokens(f)]) for name,f in axioms}
 all_tokens=[t for _,f in axioms for t in tokens(f)]
 together=balance([mac[t] for t in all_tokens])
 occ=[x for _,f in axioms for x in subs(f)]
 unique=set(occ)
 out={'status':'EMITTER_ONLY_NOT_A_TM',
  'axiom_families':len(axioms),'target_formula':F,'target_code':7,
  'term_codes':{'zero':0,'s':1,'p':3,'plus':5,'times':7,'application':'2*Cantor(a,b)'},
  'formula_codes':{'implication':'2*Cantor(a,b)','equality':'2*Cantor(a,b)+1','truth':0},
  'expanded_constructors':dict(Counter(x[0] for x in occ if not isinstance(x,str))),
  'unique_constructors':dict(Counter(x[0] for x in unique if not isinstance(x,str))),
  'macro_tokens':len(all_tokens),
  'pair2_macro_metrics':s.metrics(pair2),'individual_programs':{k:s.metrics(v) for k,v in programs.items()},
  'combined_emitter_metrics':s.metrics(together),
  'combined_emitter_boundary':s.boundary(together),
  'unverified':['outer proof enumerator and selector','register8 fourth-parameter availability','full source to physical TM compilation','numerical source semantics','unbounded simulation','formal Q comparison']}
 d=Path(__file__).parent
 (d/'q-axioms.json').write_text(json.dumps(axioms,indent=2)+'\n',encoding='utf-8')
 (d/'q-emitter-source.json').write_text(json.dumps(s.sites(together),separators=(',',':'))+'\n',encoding='utf-8')
 (d/'q-emitter-metrics.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
 print(json.dumps(out))
