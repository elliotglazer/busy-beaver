from pathlib import Path
import json,hashlib
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization')
H=ROOT/'lanes/equality-seed/full-q-n-calculus';S=ROOT/'lanes/k-schema/viable-alternative'
def load(p,pin):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
wpin='ca1fa0f1cd297eeab4814eeeb9a2a0543fc9a48359e423737a4147c50411cbad'
lpin='8d7d3aa095f7d2b9f7d5378ebe797cecca404ab5bd47196f3de856fc7e4bc429'
w=load(S/'native-c2-whole-witness-coordinate-certificate.json',wpin)
link=load(H/'native-actual-c2-fun-linked-certificate.json',lpin)
ts=w['terms'];f=next(i for i,t in enumerate(ts) if t==['NUM',1])
def imp(i):assert ts[i][0]=='I';return ts[i][1:]
def both(i):
 a,z=imp(i);assert z==f;a,nb=imp(a);b,z=imp(nb);assert z==f;return a,b
def ex(i,v):
 a,z=imp(i);assert z==f;t=ts[a];assert t[0]=='Q' and ts[t[1]]==['NUM',v]
 b,z=imp(t[2]);assert z==f;return b
sc=next(s for s in w['templates'] if s['name']=='c2Coordinates_emptySourceHasTypedUConstantMapWitnessFixed')
premise,out=imp(sc['output']);d22,ex23=both(ex(out,22));support=ex(ex23,23)
oldpayload,remainder=both(support);fun,edge=both(remainder)
assert fun==w['definitions']['Fun_h3_X11_Y12']
assert support==w['definitions']['Constant_support_body']
pool=[];ix={}
def get(c,i):
 memo={}
 def go(j):
  if j in memo:return memo[j]
  t=c['terms'][j];key=tuple(t) if t[0]=='NUM' else (t[0],go(t[1]),go(t[2]))
  if key not in ix:ix[key]=len(pool);pool.append(key)
  memo[j]=ix[key];return memo[j]
 return go(i)
assert get(w,fun)==get(link,link['definitions']['OldFixedFun22X17Y20'])
report={'status':'EXACT_STRUCTURAL_INTERFACE_PASS','whole_witness_sha256':wpin,'linked_fun_sha256':lpin,'actual_extracted_fun_id':fun,'constant_support_body':support,'shared_canonical_terms':len(pool),'source':'Extracted from the actual root output Ex22/Ex23 support body, not only the definitions map. No whole-witness independent proof review is asserted here.'}
out=Path(__file__).resolve().with_name('native-c2-fun-witness-interface-check.json')
assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))

