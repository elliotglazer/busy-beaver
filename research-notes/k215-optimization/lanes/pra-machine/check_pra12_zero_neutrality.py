"""Structural check that the emitted basis makes C0's initial code0 inert."""
from pathlib import Path
import json,hashlib
import pra_iter12_emitter as e

def term(t):
    if isinstance(t,str):return t in('a','b','c','0','1','5','9')
    return len(t)==3 and t[0]in('C','P','R') and term(t[1]) and term(t[2])
def horn(f):
    assert not isinstance(f,str) and len(f)==3
    tag,a,b=f
    if tag=='E':assert term(a)and term(b);return 0
    assert tag=='I' and a[0]=='E' and term(a[1])and term(a[2])
    return 1+horn(b)
rows=[{'index':i,'name':name,'premises':horn(f)}for i,(name,f)in enumerate(e.axioms13)]
assert len(rows)==12
out={'status':'PASS_POSITIVE_EQUATIONAL_HORN_SHAPE','templates':rows,'proof':'Each instantiated equality code2pair(a,b)+1 is positive odd. Each implication in a template has an equality antecedent and a positive Horn consequent, hence is positive. AX+MP closure consists only of code0 or positive Horn suffixes. A major0 can produce only0; a positive Horn major requires a positive odd minor, never0. Inductively remove every0 line from a finite derivation of positive target5, retaining an ordinary AX+MP derivation.','scope':'Structural check plus elementary induction argument. Does not substitute for the source-command soundness theorem.'}
Path(__file__).with_name('pra12-zero-neutrality.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
