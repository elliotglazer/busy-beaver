"""Small independent audit of formula-only PRA tag recoding; no source/runtime replay."""
from pathlib import Path
from math import isqrt
import hashlib,json
BASE=Path(__file__).parent
PRA=BASE.parent/'pra-machine'
axes=json.loads((PRA/'pra-iter12-axioms.json').read_text())
report=json.loads((PRA/'pra-equation-tag2-recoding.json').read_text())
def pair(a,b): return (a+b)*(a+b+1)//2+b
def fields(q):
    w=(isqrt(8*q+1)-1)//2
    b=q-w*(w+1)//2
    return w-b,b
def imp(a,b):return 4*pair(a,b)
def eq(t,u,tag):return 4*pair(t,u)+tag
def recode(n,src,dst):
    if n==0:return 0
    q,r=divmod(n,4)
    if r==src:return 4*q+dst
    if r==0:
        a,b=fields(q);assert a<n and b<n
        return imp(recode(a,src,dst),recode(b,src,dst))
    return n

def formula(ast,environment,tag):
    if isinstance(ast,str):return int(ast) if ast.isdecimal() else environment[ast]
    op,x,y=ast
    # This AST evaluator distinguishes formula E from fixed term It/P tags.
    return 4*pair(formula(x,environment,tag),formula(y,environment,tag))+{'I':0,'C':0,'R':2,'P':3,'E':tag}[op]

def replay(rows,tag):
    seen=[]
    for row in rows:
        op=row[0]
        if op=='T':assert len(row)==1;v=0
        elif op=='D':assert len(row)==1;v=2
        elif op=='B':assert len(row)==1;v=imp(eq(0,1,tag),1)
        elif op=='AX':
            j,a,b,c=row[1:];v=formula(axes[j][1],{'a':a,'b':b,'c':c},tag)
        else:
            assert op=='MP'
            p,q=row[1:];assert p<len(seen) and q<len(seen)
            major=seen[q];assert major%4==0
            lhs,v=fields(major//4);assert lhs==seen[p]
        seen.append(v)
    return seen

for src,dst in ((3,2),(2,3)):
    assert recode(0,src,dst)==0 and recode(1,src,dst)==1
    for a in range(64):
        for b in range(64):
            assert recode(imp(a,b),src,dst)==imp(recode(a,src,dst),recode(b,src,dst))
            assert recode(eq(a,b,src),src,dst)==eq(a,b,dst)
assert recode(316,3,2)==268 and recode(268,2,3)==316
assert recode(2,3,2)==2 and recode(2,2,3)==3
assert recode(eq(3,2,3),3,2)==eq(3,2,2) != eq(2,2,2)
assert replay(report['old_E00_proof'],3)[-1]==3
assert replay(report['new_E00_proof'],2)[-1]==2
assert replay(report['new_dummy_using_proof'],2)[-1]==2
assert replay(report['old_translation_of_dummy_using_proof'],3)[-1]==3
# The target and bridge are exact numerals under both encodings.
assert eq(0,1,3)==11 and eq(0,1,2)==10
assert imp(11,1)==316 and imp(10,1)==268
result={'status':'INDEPENDENT_PRA_TAG2_FORMULA_RECODING_PASS','arbitrary_numeric_implication_samples':8192,'unchanged_raw_equation_field_samples':8192,'initial0_and_goal1_fixed':True,'dummy_reverse_replayed':True,'bridge_both_directions':True,'scope':'Independent small arithmetic/proof checks support the accompanying all-natural structural argument; no source or machine runtime claim.',
 'sources':{name:hashlib.sha256((PRA/name).read_bytes()).hexdigest() for name in ['pra_equation_tag2.py','pra-equation-tag2-calibration.txt','pra-equation-tag2-recoding.json','pra-iter12-axioms.json']}}
(BASE/'pra-tag2-independent-audit.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
