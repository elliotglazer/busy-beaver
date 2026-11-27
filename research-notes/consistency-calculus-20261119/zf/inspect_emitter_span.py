from pathlib import Path
R=Path(__file__).resolve().parent
n={'__file__':str(R/'permute_emitter.py')}
exec(compile((R/'permute_emitter.py').read_text().split('randomgen=random.Random')[0],'setup','exec'),n)
s,sp,tree,groups,base=[n[x]for x in('s','sp','tree','groups','base')]
def walk(t,p='',i=0):
 z=i+sp.size(t)
 if i<=503 and z>=2258:
  qs=[q for q,gs in groups.items()if t in gs]
  print(p,i,z,[(q,q in n['pure'])for q in qs])
 if not s.leaf(t):walk(t[0],p+'0',i);walk(t[1],p+'1',i+sp.size(t[0]))
walk(tree)
