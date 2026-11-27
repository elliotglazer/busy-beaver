from pathlib import Path
exec((Path(__file__).resolve().parent/"counting_radix.py").read_text().split("best=None;tested=0")[0])
best=None;counts=0;by_m={}
for m in (5,6,7):
 atoms=sorted((m*cantor(x,y)+r,r,x,y) for r in range(1,m) for n in range(6) for y in range(n+1) for x in [n-y] if m*cantor(x,y)+r<100)
 for C,J,G in itertools.permutations(range(1,m),3):
  for D,H in itertools.product(set(range(1,m))-{C,J,G},repeat=2):
   for du,hu in itertools.product(range(3),repeat=2):
    if D==H and du==hu:continue
    for co,jo,go in itertools.product(range(2),repeat=3):
     # All binary shifts on second coordinate. Reflecting the fixed unary axes is independent when residues differ.
     offsets={C:co,J:jo,G:go}
     def reserved(r,x,y):return r in offsets and y>=offsets[r] or r==D and y==du or r==H and y==hu
     if reserved(3,0,0):continue
     ns=[]
     for n,r,x,y in atoms:
      if n!=3 and not reserved(r,x,y):
       ns.append(n)
       if len(ns)==5:break
     if len(ns)<5:continue
     costs=dict(a=26,b=26,c=26,F=22,T=19,I=23+m,C=23+m+C+co,J=23+m+J+jo,G=23+m+G+go,D=19+du+23+m+D,It=19+hu+23+m+H)
     costs.update({k:19+n for k,n in zip(symbols,ns)})
     emit=sum(freq[k]*costs[k] for k in freq)
     gen=1+26+costs["C"]+2+1
     whole=emit+360+6*(m-2)+162+(m-2)+gen
     run=[whole,emit,gen,m,[C,J,G,D,H],[co,jo,go],[du,hu],dict(zip(symbols,ns)),costs]
     counts+=1
     if best is None or whole<best[0]:best=run
     if m not in by_m or whole<by_m[m][0]:by_m[m]=run
print(best[:8],counts)
(here/"counting-radix-offset.json").write_text(json.dumps({"tested":counts,"best":best,"by_radix":by_m},indent=2))
