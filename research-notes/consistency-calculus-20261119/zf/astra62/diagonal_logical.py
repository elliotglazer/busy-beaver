"""Finite matrix search for the entire diagonal-rho gate calculus, with constant atoms."""
from pathlib import Path
from itertools import product
import json,re
root=Path(__file__).resolve().parent
em=(root.parent.parent/'review/zf-emitter-reference/AXSymbolicResult.lean').read_text(encoding='utf8')
tokens=re.findall(r'\(|\)|\.\w+|\d+',em.split('actualResult : Store := ⟨')[1].split(',')[0])
def parse(i):
    if tokens[i]!='(':return tokens[i],i+1
    xs=[];i+=1
    while tokens[i]!=')':
        x,i=parse(i);xs.append(x)
    return xs,i+1
tree,end=parse(0);assert end==len(tokens)
def expression(t):
    if t=='.zero':return '0'
    op=t[0]
    if op=='.atom':
        assert t[1]=='1';return 'a'
    if op=='.im':return 'I('+expression(t[1])+','+expression(t[2])+')'
    if op=='.succ':
        k=0
        while isinstance(t,list) and t[0]=='.succ':
            k+=1;t=t[1]
        if k==1:return 'm'
        if k==3:return 'e'
        assert k==2 and t[0]=='.im';return 'Q['+expression(t[1])+']'
    raise ValueError(t)
formula=expression(tree)
gate=eval('lambda I,Q,m,e,a: '+formula)
def test(n):
    counts=dict(matrix=0,diagonal=0,logical_head_assignments=0,full_gate=0)
    witness=None
    for first in product(range(1,n),repeat=n-1):
     for rest in product(range(n),repeat=n*(n-1)):
      table=(0,)+first+rest;counts['matrix']+=1
      def I(a,b):return table[n*a+b]
      def rho(a,d,h,v):return I(I(I(h,v),d),I(I(d,h),I(a,h)))
      if any(rho(a,d,h,d)!=0 for a,d,h in product(range(n),repeat=3)):continue
      counts['diagonal']+=1
      for other in product(range(n),repeat=n-1):
       Q=(0,)+other
       if any(I(Q[a],I(Q[I(a,h)],Q[h]))!=0 for a,h in product(range(n),repeat=2)):continue
       if any(I(Q[Q[h]],Q[Q[h]])!=0 for h in range(n)):continue
       for e,m in product(range(n),range(1,n)):
        if I(Q[I(e,m)],m)!=0 or I(e,I(m,m))!=0 or I(m,I(e,m))!=0:continue
        if any(I(I(Q[I(Q[h],m)],m),h)!=0 for h in range(n)):continue
        counts['logical_head_assignments']+=1
        if any(rho(a,d,h,v)!=0 for a,d,h,v in product(range(n),repeat=4)):
            counts['logical_counterexamples']=counts.get('logical_counterexamples',0)+1
        if any(gate(I,Q,m,e,a)!=0 for a in range(n)):continue
        counts['full_gate']+=1
        if witness is None:witness=dict(table=table,Q=Q,e=e,m=m)
    return dict(size=n,counts=counts,witness=witness)
out={'scope':'one designated value, constant interpreted mem and eq, variable-independent unary universal operation, all six logical heads, exact raw pointed gate, diagonal rho, GEN+MP and truth','gate':formula,'results':[test(2),test(3)]}
(root/'diagonal-logical-matrix.json').write_text(json.dumps(out,indent=2))
print(out['results'])

