from pathlib import Path
import sys,json,hashlib
P=Path(__file__).parent; ROOT=P.parents[1]
sys.dont_write_bytecode=True
sys.path[:0]=[str(ROOT/'integration'),str(ROOT/'formula-encoding/pa196-backend')]
import allocate_pa196 as a
T=a.b.read_table((ROOT/'emitter-sharing/unfold1305-214/candidate.native.tm').read_bytes().replace(b'#! start 74\n',b'#! start 0\n',1))
source=a.s.tree(json.loads((ROOT/'formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json').read_text()))
g=json.loads((P/'k214-guards.json').read_text()); changes=[]
for r in g['rows']:
 q=r['state'];role=a.s.subtree(source,r['source_prefix'])
 if q in(1305,1355):
  assert all(not a.s.leaf(ch)and T[q,bit][:2]==(bit,1)for bit,ch in enumerate(role))
  r.pop('required_full_prefix_any',None);r['required_suffix_any']=[''];r['protected_detour_rows']=[[q,0],[q,1]]
  changes.append({'state':q,'reason':'both internal edges now direct, bit-preserving right moves; child compatibility remains checked recursively'})
 elif q==1331 and r['leaves']==28:
  for oldkey,newkey in[((1356,1),(213,1)),((1357,1),(1357,1))]:
   w,d,n=a.pa.T[oldkey];assert T[newkey]==(w,d,213 if n==1356 else n),(oldkey,newkey,T[newkey],a.pa.T[oldkey])
  r.pop('required_full_prefix_any',None);r['required_suffix_any']=['1'];r['protected_detour_rows']=[[213,1],[1357,1]]
  changes.append({'state':q,'reason':'accepted helper1356-to213 redirect preserves exact protected suffix1 detour'})
g['exact_rebase_changes']=changes
(P/'k214-guards-exact.json').write_text(json.dumps(g,indent=2)+'\n')
s=(P/'allocate_k214.py').read_text().replace("/'k214-guards.json'","/'k214-guards-exact.json'")
# The accepted K allocator moved the special outer CC3 entry from18 to214.
groups,paths=a.b.decoder_map(T,source)
assert '10101' in paths[214] and a.s.subtree(source,'10101')[1]==('CC',3)
assert T[214,1]==(0,-1,108)
s=s.replace("if q==18 and bit==1 and ch==('CC',3):", "if q==214 and bit==1 and ch==('CC',3):")
s=s.replace("N[q,bit]=T[18,1]", "N[q,bit]=T[214,1]")
(P/'allocate_k214_exact.py').write_text(s)
print(json.dumps(changes))
