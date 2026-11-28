from pathlib import Path
import sys,json,hashlib,importlib.util,random
sys.dont_write_bytecode=True
out=Path.cwd()
L=Path(sys.argv[1])
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
sys.path.insert(0,str(L/'physical-folds'));from ci1_tail_guard import ci1_bad_sites
spec=importlib.util.spec_from_file_location('efa_builder',L/'efa-runtime/efa_pa_driver.py');b=importlib.util.module_from_spec(spec);spec.loader.exec_module(b)
s=e.s;sp=e.sp
path=L/'efa-runtime/efa-next/efa19-identity25.sites.json'
assert hashlib.sha256(path.read_bytes()).hexdigest()=='f49f470d3d4c00cd00d02760b77f3bdce89cd96edb6512a8f4e64f74eaca3ebc'
rows=json.loads(path.read_text());old=s.tree(rows);ow=e.flat(old)
mac=dict(b.mac);inc=('CI',1);four=((inc,inc),(inc,inc));mac['25']=(mac['21'],four);mac['29']=(mac['25'],four)
C=lambda a,b:('C',a,b)
Eq=lambda a,b:('E',a,b)
axs=[Eq(C('29','0'),C('1','0')), Eq(C('29','1'),C('21','29'))]
def tree(f):
 if isinstance(f,str):return mac[f]
 return ((tree(f[1]),tree(f[2])),mac[f[0]])
newmac=[tree(f) for f in axs]
add=sum((e.flat(a) for a in newmac),())
# Preserve every old emitter opcode; the final bridge is a closed block.
bridge=b.axioms[-1]
toks=b.tokens(bridge);bridgeword=sum((e.flat(mac[t]) for t in toks),())
end=6359;start=end-len(bridgeword)
assert ow[start:end]==bridgeword
# Can also attach at an earlier complete schema boundary after both variable readers.
order=[10]+list(range(5))+list(range(6,10))+list(range(11,20))+[20]
def fix(f):
 if isinstance(f,str):return f
 if list(f)==['P','5','9']:return '25'
 return (f[0],fix(f[1]),fix(f[2]))
at=99;bounds=[]
for j in order:
 tok=b.tokens(fix(b.axioms[j]));word=sum((e.flat(mac[t]) for t in tok),())
 assert ow[at:at+len(word)]==word
 bounds.append((at,at+len(word)));at+=len(word)
assert at==end
for left,right in [bounds[-1]]+bounds[1:-1]:
 forest=sp.closed_forest(old,left,right); orig=sp.serial(forest)
 for style in range(6):
  seq=[newmac[0],newmac[1],orig]
  if style==0:z=(seq[0],(seq[1],seq[2]))
  elif style==1:z=((seq[0],seq[1]),seq[2])
  else:
   ts=[mac[t] for f in axs for t in b.tokens(f)]
   pieces=([b.balance(ts),orig] if style==2 else [sp.serial(ts),orig] if style==3 else ts+list(forest))
   z=b.balance(pieces) if style!=5 else sp.serial(pieces)
  new=sp.apply_closed_splices(old,{(left,right):z});nr=s.sites(new)
  assert e.flat(new)==ow[:left]+add+ow[left:]
  if ci1_bad_sites(nr):continue
  if nr[50][0]!=rows[50][0]:continue
  assert s.graph_intervals(nr)==s.graph_arithmetic(nr)[0]
  (out/'sefa21.sites.json').write_bytes(s.compact(nr))
  report=dict(axioms=axs,source_sites=len(nr),baseline_sites=len(rows),insertion=left,style=style,source_sha256=hashlib.sha256(s.compact(nr)).hexdigest(),metrics=s.metrics(new),status='Source prototype. No runtime or consistency verification.')
  (out/'source.json').write_text(json.dumps(report,indent=2));print(json.dumps(report));sys.exit(0)
raise RuntimeError('no site-safe placement')

