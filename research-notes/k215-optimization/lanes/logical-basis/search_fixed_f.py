"""Bounded matrix obstruction search for rho8 with U fixed to falsum.
This checks only the propositional fragment, not the retained K theory.
"""
from itertools import product
import json
from pathlib import Path
V=range(3); F=0; T=1
results=[]
for designated in ({1},{1,2}):
  for efq in (False,True):
    survivors=0; witnesses=[]
    for tab in product(V,repeat=9):
      def I(a,b):return tab[3*a+b]
      if I(T,T)!=T:continue
      if any(I(a,b) in designated for a in designated for b in V if b not in designated):continue
      if efq and any(I(F,a) not in designated for a in V):continue
      if any(I(I(I(c,F),a),I(I(a,c),I(b,c))) not in designated for a,b,c in product(V,repeat=3)):continue
      survivors+=1
      bad_k=next(((a,b) for a,b in product(V,repeat=2) if I(a,I(b,a)) not in designated),None)
      bad_s=next(((a,b,c) for a,b,c in product(V,repeat=3) if I(I(a,I(b,c)),I(I(a,b),I(a,c))) not in designated),None)
      if (bad_k or bad_s) and len(witnesses)<2:witnesses.append({'implication':list(tab),'bad_K':bad_k,'bad_S':bad_s})
    results.append({'designated':sorted(designated),'EFQ':efq,'matrices_satisfying_fixed_F_rho8':survivors,'incomplete_fragment_witnesses':witnesses})
p=Path(__file__).with_name('fixed-f-matrix-results.json');p.write_text(json.dumps(results,indent=2)+'\n');print(json.dumps(results))
