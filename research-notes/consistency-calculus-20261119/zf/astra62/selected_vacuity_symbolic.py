from pathlib import Path
here=Path(__file__).resolve().parent
exec((here/'full_h2_dup_price.py').read_text().split('records=[]')[0])
part=code[code.index("Z=('zero',)"):code.index('result,trace=')]
x={};exec(part.replace("if op=='push':","if op=='dup':stack.insert(0,t)\n  elif op=='push':"),x)
I=lambda a,b:('im',a,b)
orig=expected[0]; antecedent,F=orig[1:]
A,tail=antecedent[1:]
B,Q=tail[1:]
for flag,V in ((0,B),(1,A)):
 new=[];count=0
 for j,op in enumerate(ops):
  a,b=bind[j]
  if 2258<=a<2504 or j==301:continue
  if a==2584:new+=['incT']*(2*flag)+['dup']
  if 2584<=a<2664:continue
  new.append(op)
 ans=x['run'](new)[0]
 assert ans[0]==I(I(V,Q),F) and ans[1:]==expected[1:]
print('both branches exact')
