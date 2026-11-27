"""Independent coordinate/parity/H2 row validation; no production checker imports."""
from pathlib import Path
import sys,json,hashlib,copy
BASE=Path(__file__).resolve().parent.parent
P=BASE/"q218-interface-20261127"
sys.path.insert(0,str(P))
import coordinate_translation as c
import coordinate_proofs as p
import coordinate_parity_proofs as a
import coordinate_commutation as h
def V(i):return ("v",i)
def I(x,y):return ("i",x,y)
F=("f",)
def E(x,y):return ("e",x,y)
def All(x,b):return ("all",x,b)
def tv(t):
 if t[0]=="v":return {t[1]}
 return set().union(*(tv(x) for x in t[1:]))
def fv(f):
 if f[0]=="f":return set()
 if f[0] in ("e","m"):return tv(f[1])|tv(f[2])
 if f[0]=="i":return fv(f[1])|fv(f[2])
 return fv(f[2])-{f[1]}
def ts(t,x,z):
 return z if t==V(x) else t if t[0]=="v" else (t[0],*(ts(k,x,z) for k in t[1:]))
def su(f,x,z):
 if f[0]=="f":return f
 if f[0] in ("e","m"):return (f[0],ts(f[1],x,z),ts(f[2],x,z))
 if f[0]=="i":return I(su(f[1],x,z),su(f[2],x,z))
 y=f[1]
 if y==x:return f
 if x in fv(f[2]) and y in tv(z):raise ValueError("capture")
 return All(y,su(f[2],x,z))
A,B,C=V(5),V(6),V(7)
axioms={
 "ref":All(5,E(A,A)),
 "sym":All(5,All(6,I(E(A,B),E(B,A)))),
 "trans":All(5,All(6,All(7,I(E(A,B),I(E(B,C),E(A,C))))))
}
for bit,tag in [(0,"l"),(1,"r")]:
 axioms["project",bit]=All(5,All(6,E((tag,("p",A,B)), B if bit else A)))
 axioms["congr",bit]=All(5,All(6,I(E(A,B),E((tag,A),(tag,B)))))
def refs(i,*xs):return all(type(x)is int and 0<=x<i for x in xs)
def check_nd(rows):
 try:
  for k,(r,g,f,d) in enumerate(rows):
   if not isinstance(g,frozenset):return False
   if r=="T":
    if g or axioms.get(d)!=f:return False
   elif r=="hyp":
    if g!=frozenset([f]) or d!=():return False
   elif r=="intro":
    hyp,j=d
    if not refs(k,j) or f!=I(hyp,rows[j][2]) or g!=rows[j][1]-{hyp}:return False
   elif r=="MP":
    j,l=d
    if not refs(k,j,l) or rows[j][2]!=I(rows[l][2],f) or g!=rows[j][1]|rows[l][1]:return False
   elif r=="elim":
    j,t=d
    if not refs(k,j) or rows[j][2][0]!="all" or g!=rows[j][1]:return False
    if su(rows[j][2][2],rows[j][2][1],t)!=f:return False
   elif r=="gen":
    j,eig=d
    if not refs(k,j) or f[0]!="all" or g!=rows[j][1]:return False
    if eig in fv(f) or any(eig in fv(q) for q in g):return False
    if rows[j][2]!=su(f[2],f[1],V(eig)):return False
   elif r=="DNE":
    j,=d
    if not refs(k,j) or rows[j][2]!=I(I(f,F),F) or g!=rows[j][1]:return False
   else:return False
  return bool(rows)
 except (ValueError,TypeError,IndexError,KeyError):return False
def check_hilbert(rows):
 try:
  for k,(r,f,d) in enumerate(rows):
   if r=="T":
    if axioms.get(d)!=f:return False
   elif r=="UI":
    if f[0]!="i" or f[1][0]!="all" or su(f[1][2],f[1][1],d)!=f[2]:return False
   elif r=="MP":
    j,l=d
    if not refs(k,j,l) or rows[j][1]!=I(rows[l][1],f):return False
   else:return False
  return bool(rows)
 except (ValueError,TypeError,IndexError,KeyError):return False
def allnames(f):
 if f[0]=="v":return {f[1]}
 ans={f[1]} if f[0]=="all" else set()
 for q in f[1:]:
  if isinstance(q,tuple):ans|=allnames(q)
 return ans
stats={"coordinate_equations":0,"coordinate_rows":0,"parity_roots":0,"parity_rows":0,"commutation_packets":0,"commutation_rows":0,"negative_controls":0}
for n in [1,2,3,5,8]:
 out=p.Proof()
 for i in range(n):
  for j in range(n):
   for env in [V(2),c.update(n,(i+1)%n,V(2),V(4))]:
    z=c.get(n,(j+1)%n,V(4))
    root=p.coordinate_proof(out,n,i,j,env,z)
    assert out.form(root)==E(c.get(n,j,c.update(n,i,env,z)),z if i==j else c.get(n,j,env))
    stats["coordinate_equations"]+=1
 assert check_hilbert(out.rows)
 assert set().union(*(allnames(row[1]) for row in out.rows))<=set(range(8))
 stats["coordinate_rows"]+=len(out.rows)
for n in [1,2,4,7]:
 forms=[("f",)]+[(tag,i,j) for tag in ("eq","rho") for i in range(n) for j in range(n)]
 for depth in range(24):
  b=forms[-1]
  forms.append(("all",depth%n,("i",b,("all",(depth+1)%n,forms[depth%len(forms)]))))
 packet,bank=a.parity_bank(n,forms)
 assert check_nd(packet.rows)
 for (f,q),root in bank.items():
  assert not packet.ctx(root)
  assert packet.form(root)==All(2,I(c.translate(f,n,V(2),q),c.translate(f,n,V(2),1-q)))
 assert set().union(*(allnames(row[2]) for row in packet.rows))<={0,1,2,3}
 stats["parity_roots"]+=len(bank);stats["parity_rows"]+=len(packet.rows)
 for i,j in sorted({(0,0),(0,n-1),(n-1,0),(n-1,n-1)}):
  body=("i",("all",j,("rho",i,j)),("all",i,("i",("eq",j,i),("all",j,("eq",i,i)))))
  for q in (0,1):
   out=h.commute(n,i,j,body,q)
   assert check_nd(out.rows) and not out.ctx(len(out.rows)-1)
   assert set().union(*(allnames(row[2]) for row in out.rows))<=set(range(8))
   stats["commutation_packets"]+=1;stats["commutation_rows"]+=len(out.rows)
# Scope, capture, endpoint, assumption, reference and DNE mutations.
f=E(V(3),V(3))
bad=[
 [("hyp",frozenset([f]),f,()),("gen",frozenset([f]),All(3,f),(0,3))],
 [("hyp",frozenset([All(0,All(1,E(V(0),V(1))))]),All(0,All(1,E(V(0),V(1)))),()),
  ("elim",frozenset([All(0,All(1,E(V(0),V(1))))]),All(1,E(V(1),V(1))),(0,V(1)))],
 [("hyp",frozenset(),f,())],
 [("T",frozenset(),F,"ref")],
 [("hyp",frozenset([f]),f,()),("MP",frozenset([f]),F,(1,0))],
 [("hyp",frozenset([f]),f,()),("DNE",frozenset([f]),F,(0,))],
]
for rows in bad:assert not check_nd(rows);stats["negative_controls"]+=1
out=h.commute(4,0,3,("all",1,("rho",0,3)),0)
for kind in ["intro","MP","elim","gen","DNE","T"]:
 idx=next(i for i,r in enumerate(out.rows) if r[0]==kind)
 rows=list(out.rows);r,g,f,d=rows[idx];rows[idx]=(r,g,E(V(99),V(98)),d)
 assert not check_nd(rows)
 stats["negative_controls"]+=1
sources={}
for name in ["coordinate_translation.py","coordinate_proofs.py","coordinate_parity_proofs.py","coordinate_commutation.py","FIXED-VARIABLE-COORDINATES.md"]:
 path=P/name;sources[name]={"bytes":path.stat().st_size,"sha256":hashlib.sha256(path.read_bytes()).hexdigest()}
receipt={"status":"PASS","scope":"Supplied coordinate equations, two-parity closed ND packets and H2 commutation only. No full native compiler or blank-search theorem.","statistics":stats,"source_pins":sources}
target=Path(__file__).with_name("coordinate-independent.json")
target.write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
print(json.dumps(receipt,indent=2))
