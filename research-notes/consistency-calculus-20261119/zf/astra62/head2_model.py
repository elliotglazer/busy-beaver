from pathlib import Path
from itertools import product
import re,json
root=Path(__file__).resolve().parent
src=(root.parent.parent/'review/zf-emitter-reference/AXSymbolicResult.lean').read_text(encoding='utf8')
tokens=re.findall(r'\(|\)|\.\w+|\d+',src.split('actualResult : Store := ⟨')[1].split(',')[0])
def parse(i):
    if tokens[i]!='(':return tokens[i],i+1
    args=[];i+=1
    while tokens[i]!=')':
        x,i=parse(i);args.append(x)
    return args,i+1
t,end=parse(0);assert end==len(tokens)
def var(t):
    if t==['.atom','1']:return 'a'
    if t==['.add',['.atom','3'],['.atom','4']]:return 'h'
    if t==['.add',['.atom','2'],['.atom','5']]:return 'd'
    raise AssertionError(t)
def expr(t):
    if t==['.atom','1']:return 'A'
    if t[0]=='.im':return 'I('+expr(t[1])+','+expr(t[2])+')'
    k=0
    while isinstance(t,list) and t[0]=='.succ':k+=1;t=t[1]
    if k==1 and t=='.zero':return 'False'
    assert t[0]=='.im',t
    if k==1:return 'M('+var(t[1])+','+var(t[2])+')'
    if k==2:return expr(t[1])
    if k==3:return 'False'
    raise AssertionError(k)
code=expr(t);fn=eval('lambda a,d,h,A,M,I:'+code)
print(code)
rows=[]
for d,h in [(1,1),(1,2)]:
    for A,D,H in product((False,True),repeat=3):
        a=0;vals={a:A,d:D,h:H}
        if d==h and D!=H:continue
        val=fn(a,d,h,A,lambda x,y:x!=y and vals[y],lambda x,y:not x or y)
        rows.append([d==h,A,D,H,val])
print(rows);assert all(r[-1] for r in rows)
(root/'head2-delete-gate.json').write_text(json.dumps({'collapsed_gate':code,'cases':rows},indent=2))

