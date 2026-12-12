"""Regenerate the KP register decoder using the KP350 graft checker."""
from pathlib import Path
import hashlib,json,sys
if not __debug__: raise RuntimeError("Enable assertions")
sys.dont_write_bytecode=True
P=Path(sys.argv[1]);out=Path(sys.argv[2])
sys.path.insert(0,str(P/'source/native'));sys.path.insert(0,str(P/'source'))
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
for name,digest in json.loads((P/'SHA256SUMS.json').read_bytes()).items():assert sha(P/name)==digest,name
import native_kp as n
import grammar
from short_gate import term
from build import I,DEC,halt
from link_audit350 import audit
n.gate,cs=term(0,False);n.gateword=n.assemble(n.gate)
assert len(cs)==14 and halt==192
heads=[op for t in n.heads(n.eq) for op in n.assemble(t)]
def immutable(v):return tuple(map(immutable,v)) if type(v)==list else v
trees=immutable(json.loads((out/'trees.json').read_bytes()))
def partition(word,prefixes,unused):
 assert word in (heads,n.gateword)
 arr=trees[int(word==n.gateword)]
 assert len(arr)==len(prefixes)
 for tree,p in zip(arr,prefixes):
  z,h=grammar.shape(tree)
  assert z+len(p)-len(p.rstrip("0"))<=6 and h+len(p)<=38
 return arr
grammar.phrase_chunks=partition
raw,events,_=n.compile_two(0)
audit_report=audit(n,events)
windows,used=n.replay(raw,events)
steps=n.blank(raw)
covered=n.live_arms(raw,used,steps)
assert (len(events),windows,steps)==(7152,16258,44269)
kernel=set(I+DEC+[79,96,111,118,124,125,134,117,129])
for q in kernel:
 for b in (0,1):
  assert (q,b) in covered and raw[q,b]==n.donor_table[q,b]
qs=sorted(set(q for q,b in raw));N=len(qs);index={q:i for i,q in enumerate(qs)};index[halt]=N
assert qs[0]==0 and halt not in qs
if '--build' in sys.argv:
 packed=[];mask=bytearray()
 for q in qs:
  for b in (0,1):
   mask.append(int((q,b) in covered))
   w,d,t=raw.get((q,b),(b,1,q));packed.append(4*index[t]+2*(d==1)+w)
 (out/'raw.json').write_text(json.dumps(packed))
 (out/'mask.bin').write_bytes(mask)
 (out/'start.json').write_text(json.dumps({'size':N,'map':list(range(N))}))
 print('raw',N,'mask',len(covered));quit()
witness=json.loads((out/'fold.json').read_bytes());size=witness['size']
assert len(witness['map'])==N
p={q:witness['map'][i] for i,q in enumerate(qs) if witness['map'][i]>=0}
assert set(p.values())==set(range(size)) and p[0]==0
p[halt]=size;final={}
for q,b in covered:
 w,m,t=raw[q,b];val=w,m,p[t]
 assert final.setdefault((p[q],b),val)==val
for q in range(size):
 for b in (0,1):final.setdefault((q,b),(b,1,q))
data=''.join(f"{q} {b} {w} {'R' if m==1 else 'L'} {j}\n" for (q,b),(w,m,j) in sorted(final.items())).encode()
assert data==(out/'machine.tm').read_bytes()
assert len(final)==2*size and sum(dst==size for w,m,dst in final.values())==1
assert sha(out/'machine.tm')==witness['sha256']
n.squares(raw,final,p,covered)
q,h,tape=n.startup(raw,steps)
assert (q,h,len(tape))==(157,-121,186)
assert n.startup(final,steps)==(p[q],h,tape)
bad=dict(final);w,d,t=bad[0,0];bad[0,0]=1-w,d,t
try:n.squares(raw,bad,p,covered)
except AssertionError:pass
else:raise AssertionError("bad startup write accepted")
print(json.dumps({'states':size,'raw':N,'sha256':sha(out/'machine.tm'),'treeSHA256':sha(out/'trees.json'),'windows':windows,'kernel':len(kernel),'coverage':len(covered),'startup':steps,'audit':audit_report},indent=2))
