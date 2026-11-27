from pathlib import Path
import hashlib,json,re,sys
out=Path(__file__).resolve().parent
base=out.parent/"NF_AxCount_194";sys.path.insert(0,str(base))
from verify import register_program
def read(p):return json.loads(p.read_bytes())
def tokens(file,name):
 s=(base/"lean/upstream"/file).read_text(encoding="utf8")
 return re.findall(r"\.(\w+)",re.search(r"def "+name+r" : List Macro :=\s*\[([^\]]+)\]",s).group(1))
native=tokens("C200Rows.lean","nativeBRowTokens"); original=tokens("NumericalEmitterBatch.lean","tokens5")
assert native[4:8]==["push0","ap","push0","ap"] and native[:4]+native[8:]==original
src=read(out/"cut.sites.json");rows=read(out/"native-pair189.sites.json")
A,B=map(register_program,(src,rows))
def translate(i):
 if i==746:return 746
 if i>=836:return i-88
 assert i<746;return i
for i in [*range(746),*range(836,len(src))]:
 j=translate(i);op,arg,arcs=A[i];assert B[j]==(op,arg,tuple(map(translate,arcs)))
 assert src[i]==rows[j]
assert B[746]==("CI",1,(747,))
assert B[747][0:2]==("CD",1) and B[747][2][1]==748 and rows[747][0].endswith("0")
def sha(p):return hashlib.sha256((out/p).read_bytes()).hexdigest()
print(json.dumps({"rows":len(rows),"unchanged_sites":len(rows)-2,"pass_pair":[746,747],"table_sha256":sha("native-pair189-reuse-trimmed.tm"),"source_sha256":sha("native-pair189.sites.json")},indent=2))
