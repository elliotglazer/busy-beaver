"""Print the complete literal finite grammar as readable mathematical clauses."""
from pathlib import Path
import sys
sys.dont_write_bytecode=True
import rules as r
arity=dict(zip(r.names,[0,1,2,2,2,1,0,2,2,2,1,0,1,1,1,1,1,1,1,2,3,3,3,1]))
tags={r.atom(i+1):name for i,name in enumerate(r.names)}
def args(tree,n):
    if n==0:
        assert tree==r.O;return []
    if n==1:return [tree]
    assert isinstance(tree,r.Pair)
    return [tree.l]+args(tree.r,n-1)
def show(x):
    if isinstance(x,str):return x
    if x==r.O:return 'O'
    assert isinstance(x,r.Pair)
    if x.l==r.O:return '{'+show(x.r)+'}^{+}'
    name=tags[x.l];aa=[show(y) for y in args(x.r,arity[name])]
    if name=='Zero':return '0'
    if name=='Bot':return r'\bot'
    if name=='Var':return 'v_{'+aa[0]+'}'
    if name=='Succ':return 'S('+aa[0]+')'
    if name in ('Add','Mul','Pow'):
        return '('+aa[0]+{'Add':'+','Mul':r'\cdot ','Pow':'^{'}.get(name)+aa[1]+('}' if name=='Pow' else '')+')'
    if name=='Eq':return '('+aa[0]+'='+aa[1]+')'
    if name=='Lt':return '('+aa[0]+'<'+aa[1]+')'
    if name=='Imp':return '('+aa[0]+r'\to '+aa[1]+')'
    if name=='All':return r'\forall('+aa[0]+')'
    return '\\operatorname{'+name+'}'+('('+','.join(aa)+')' if aa else '')
out=[]
for k,(name,head,ps) in enumerate(r.rules):
    out.append(r'\noindent\textbf{'+str(k)+'. '+name.replace('_',r'\_')+r'}\par\nopagebreak')
    pre=r'\quad '.join(show(p) for p in ps) or r'\strut'
    h=show(head)
    if name=='order-definition':
        h=r'\operatorname{D}\bigl((t<u)\leftrightarrow\exists((v+S(v_O))=w)\bigr)'
    # Resize only particularly long implications; all exact premises remain visible.
    out.append(r'\[\frac{\begin{gathered}'+pre+r'\end{gathered}}{'+h+r'}\]')
Path('clauses.tex').write_text('\n'.join(out)+'\n',encoding='utf-8')
print('Printed',len(r.rules),'clauses.')