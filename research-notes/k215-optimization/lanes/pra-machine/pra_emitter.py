"""Price the PRA finite Horn emitter using the existing K arithmetic macros.
This measures emitter structure only, not a whole Turing machine.
"""
from pathlib import Path
from collections import Counter
import sys,json
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'formula-encoding'))
import encoding_experiment as e
s=e.s;sp=e.sp
C=lambda a,b:('C',a,b)
P=lambda a,b:('P',a,b)
Rec=lambda a,b:('R',a,b)
E=lambda a,b:('E',a,b)
Imp=lambda a,b:('I',a,b)
a,b,c='a','b','c'
z,suc,l,r='0','1','5','9'
ident=P(l,r);base=P(z,ident);step=P(C(suc,l),r)
D=lambda f:P(l,P(f,r))
common=[
 ('assoc',E(C(C(a,b),c),C(a,C(b,c)))),
 ('right_id',E(C(a,ident),a)),
 ('zero',E(C(z,a),z)),
 ('left_proj',E(C(l,P(a,b)),a)),
 ('right_proj',E(C(r,P(a,b)),b)),
 ('pair_eta',E(P(C(l,a),C(r,a)),a)),
 ('rec_base',E(C(Rec(a,b),base),a)),
 ('rec_step',E(C(Rec(a,b),step),C(b,D(Rec(a,b))))),
 ('common_origin',Imp(E(c,a),Imp(E(c,b),E(a,b)))),
 ('compose_left',Imp(E(a,b),E(C(a,c),C(b,c)))),
 ('compose_right',Imp(E(a,b),E(C(c,a),C(c,b)))),
]
unique=('unique',Imp(E(C(a,base),b),Imp(E(C(a,step),C(c,D(a))),E(a,Rec(b,c)))))
axioms14=common+[
 ('pair_left',Imp(E(a,b),E(P(a,c),P(b,c)))),
 ('pair_right',Imp(E(a,b),E(P(c,a),P(c,b)))),unique]
axioms13=common+[
 ('pair_ext',Imp(E(C(l,a),C(l,b)),Imp(E(C(r,a),C(r,b)),E(a,b)))),unique]
inc=('CI',1)
four=((inc,inc),(inc,inc));two=(inc,inc)
replaced=0

def shorten(t):
 global replaced
 if t==four:replaced+=1;return two
 if s.leaf(t):return t
 return tuple(shorten(x) for x in t)
pair2=shorten(e.mac['I']);assert replaced==1
pair4=e.mac['I']
mac={k:e.mac[k] for k in ('a','b','c')}
for n in (0,1,5,9):mac[str(n)]=e.mac['Z'] if n==0 else sp.serial([e.mac['Z']]+[inc]*n)
mac.update({'C':pair4,'P':sp.serial([pair4,inc,inc,inc]),'R':sp.serial([pair4,inc,inc]),
            'I':pair2,'E':(pair2,inc)})

def tokens(t):return [t] if isinstance(t,str) else tokens(t[1])+tokens(t[2])+[t[0]]
def balance(xs):
 if len(xs)==1:return xs[0]
 k=len(xs)//2;return balance(xs[:k]),balance(xs[k:])
def subs(t):
 yield t
 if not isinstance(t,str):
  yield from subs(t[1]);yield from subs(t[2])
def measure(axes):
 ts=[t for _,f in axes for t in tokens(f)]
 program=balance([mac[t] for t in ts])
 occ=[t for _,f in axes for t in subs(f)]
 return {'axioms':len(axes),'macro_tokens':len(ts),
         'expanded_constructors':dict(Counter(x[0] for x in occ if not isinstance(x,str))),
         'unique_constructors':dict(Counter(x[0] for x in set(occ) if not isinstance(x,str))),
         'combined_emitter_metrics':s.metrics(program),'combined_boundary':s.boundary(program)},program

if __name__=='__main__':
 out={'status':'EMITTER_ONLY_NOT_WHOLE_TM','max_unrestricted_parameters':3,
      'propositional_axioms':0,'term_code':'C=4pair; Rec=4pair+2; P=4pair+3; Z,S,L,R=0,1,5,9',
      'formula_code':'Imp=2pair; E=2pair+1','target_code':5}
 d=Path(__file__).parent
 for name,axes in [('horn14',axioms14),('horn13',axioms13)]:
  m,p=measure(axes);out[name]=m
  (d/(name+'-axioms.json')).write_text(json.dumps(axes,indent=2)+'\n',encoding='utf-8')
  (d/(name+'-emitter-source.json')).write_text(json.dumps(s.sites(p),separators=(',',':'))+'\n',encoding='utf-8')
 (d/'pra-emitter-metrics.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
 print(json.dumps(out,indent=2))
