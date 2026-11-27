from pathlib import Path
import sys,json
sys.path.insert(0,str(Path('lanes/formula-encoding/pa196-backend').resolve()))
import baseline as p
rows=json.loads(Path('lanes/efa-runtime/efa20-runtime-0.sites.json').read_text());t=p.s.tree(rows)
def visit(n,i=0,path=''):
 j=i+p.sp.size(n)
 if i<=6655<j and not p.s.leaf(n):
  print(path,i,j,p.sp.boundary(n),'children',p.sp.size(n[0]),p.sp.size(n[1]))
  visit(n[0],i,path+'0');visit(n[1],i+p.sp.size(n[0]),path+'1')
visit(t)
