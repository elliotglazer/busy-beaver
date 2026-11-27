from head2_model import *
def pp(t):
    if t==['.atom','1']:return 'R'
    if t[0]=='.im':return '('+pp(t[1])+' -> '+pp(t[2])+')'
    n=0
    while isinstance(t,list) and t[0]=='.succ':n+=1;t=t[1]
    if t=='.zero':return 'F'
    if n==2:return '(all '+var(t[2])+'. '+pp(t[1])+')'
    return var(t[1])+(' in ' if n==1 else ' = ')+var(t[2])
print(pp(t))
