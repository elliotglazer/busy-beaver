import zipfile,json,difflib
from collections import Counter
from pathlib import Path
old=zipfile.ZipFile('upstream177.zip')
new_path=Path('NF173_Portable_Verification.zip')
if not new_path.is_file(): new_path=Path('../../../../upstream/wlad-svennik/notes/nf-bb173/NF173_Portable_Verification.zip')
new=zipfile.ZipFile(new_path)
u=json.loads(old.read('source.sites.json'));v=json.loads(new.read('NF173_Portable_Verification/machine/source.sites.json'))
ops=lambda ls:[(op,(k if op not in ('CI','CD') else -1)) for path,op,k in ls]
m=difflib.SequenceMatcher(None,ops(u),ops(v),autojunk=False)
for b in sorted(m.get_matching_blocks(),key=lambda b:-b.size)[:6]:
 print(b,Counter((u[b.a+i][2],v[b.b+i][2]) for i in range(b.size) if u[b.a+i][1] in ('CI','CD')).most_common(12))
rename=[1,5,2,0,6,4,3,7,8]
def sig(l):
 p,op,k=l
 return (op,rename[k] if op in ('CI','CD') else k)
for tag,a,b,c,e in difflib.SequenceMatcher(None,[sig(l) for l in u],[tuple(l[1:]) for l in v],autojunk=False).get_opcodes():
 print(tag,a,b,c,e)
 if tag!='equal':
  for i in range(max(0,c-3),min(len(v),e+3)): print('new',i,v[i])
  for i in range(max(0,a-3),min(len(u),b+3)): print('old',i,u[i])
import types
module=types.ModuleType('checker')
exec(old.read('check_source.py'),module.__dict__)
_,ue=module.instructions(old.read('source.sites.json'))
_,ve=module.instructions(new.read('NF173_Portable_Verification/machine/source.sites.json'))
def mp(i):
 if i is None:return None
 if i<39:return i
 if i<42:return 39
 if i<388:return i-3
 return i+16
diff=[]
for i in range(len(u)):
 if 39<=i<42:continue
 e=tuple(map(mp,ue[i]))
 f=tuple(ve[mp(i)])
 if e!=f:diff.append((i,mp(i),e,f))
print('edge differences',diff)
print('insert',[(i,v[i][1:],ve[i]) for i in range(385,404)])
print('deleted',[(i,u[i][1:],ue[i]) for i in range(39,42)])
print('next-copy', [v[i][1:] for i in range(385,404)]==[v[i][1:] for i in range(404,423)])
print('nextedges',[(i,v[i][1:],ve[i]) for i in range(404,425)])
print('ingress',[(i,k) for i,e in enumerate(ve) for k in e if k!=None and 385<=k<423 and (i<385 or i>=423)])
original=zipfile.ZipFile('upstream181.zip')
rows181,edges181=module.instructions(original.read('source.sites.json'))
assert len(rename)==len(set(rename))==9
assert list(difflib.SequenceMatcher(None,[sig(l) for l in u],[tuple(l[1:]) for l in v],autojunk=False).get_opcodes())==[('equal',0,39,0,39),('delete',39,42,39,39),('equal',42,388,39,385),('insert',388,388,385,404),('equal',388,2960,404,2976)]
assert diff==[(384,381,(382,404),(382,385))]
assert [v[i][1:] for i in range(385,404)]==[v[i][1:] for i in range(404,423)]
assert all(tuple(j+19 for j in ve[i])==tuple(ve[i+19]) for i in range(385,404))
for q in range(419,2849):
 assert sig(rows181[q])==tuple(v[q+4][1:])
 assert tuple(t+4 for t in edges181[q])==tuple(ve[q+4])
print('checked 2430 suffix leaves and all signed successors against NF181')
import hashlib
raw173=new.read('NF173_Portable_Verification/machine/source.sites.json')
assert raw173==new.read('NF173_Portable_Verification/reference/NF174-source.sites.json')
assert hashlib.sha256(raw173).hexdigest()=='ce0fb9873e0546d3c691c50ed7f1ec1f04729e5fc961bc6e24f825a35e1cb702'
print('NF173 and reference NF174 signed source identities checked')

