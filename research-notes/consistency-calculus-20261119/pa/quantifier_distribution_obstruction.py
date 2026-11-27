"""Verify one explicit nonnormal Boolean operator, not a matrix search."""
from pathlib import Path
import itertools,json
P=Path(__file__).resolve().parent
TOP=7
neg=lambda x:TOP^x
imp=lambda x,y:neg(x)|y
g=lambda x:TOP if x==0 else 0 if x==TOP else x
box=lambda x:neg(g(x))
diamond=lambda x:neg(box(neg(x)))
def main():
    assert all(g(g(x))==x for x in range(8))
    assert box(TOP)==TOP
    assert all(diamond(box(x))==x for x in range(8))
    assert all(imp(diamond(box(x)),x)==TOP for x in range(8))
    assert all(imp(box(box(x)),box(box(x)))==TOP for x in range(8))
    assert all(imp(imp(imp(c,u),a),imp(imp(a,c),imp(b,c)))==TOP
               for a,b,c,u in itertools.product(range(8),repeat=4))
    a,h=1,3
    value=imp(box(a),imp(box(imp(a,h)),box(h)))
    assert value==5 and value!=TOP
    out={'status':'EXPLICIT_REDUCED_MODAL_COUNTERMODEL','carrier':'Subsets of a three-element set, represented by bit masks 0..7','designated':7,
      'g_table':[g(x)for x in range(8)],'box_table':[box(x)for x in range(8)],
      'validated':['classical propositional tautologies','unrestricted rho8','modus ponens','closed generalization','H1','H2 with every label interpreted by the same box'],
      'H6_counterexample':{'A':a,'H':h,'value':value},
      'scope_exclusion':'Does not validate H3, H4, H5 or the pointed-separation gate. This proves no independence result for their full extension.'}
    (P/'quantifier-distribution-obstruction.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
if __name__=='__main__':main()
