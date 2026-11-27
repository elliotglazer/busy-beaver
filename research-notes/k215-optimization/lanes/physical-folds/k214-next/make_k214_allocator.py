from pathlib import Path
import sys,json,hashlib
ROOT=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes')
OWN=Path(__file__).parent
sys.dont_write_bytecode=True
sys.path[:0]=[str(ROOT/'integration'),str(ROOT/'formula-encoding/pa196-backend')]
import allocate_pa196 as a
SRC=ROOT/'formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json'
TAB=ROOT/'emitter-sharing/unfold1305-214/candidate.native.tm'
raw=TAB.read_bytes();T=a.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n',1));tree=a.s.tree(json.loads(SRC.read_text()))
groups,paths=a.b.decoder_map(T,tree)
kept=[];omitted=[]
for r in json.loads((ROOT/'physical-folds/pa196-complete-entry-guards.json').read_text())['rows']:
 q=r['state'];role=a.s.subtree(a.pa.tree,r['source_prefix'])
 if role not in groups.get(q,set()):continue
 if any(T.get(tuple(k))!=a.pa.T.get(tuple(k))for k in r['protected_detour_rows']):
  ps=[p for p in paths[q]if a.s.subtree(tree,p)==role]
  local=set()
  for pref in ps:
   for bit,ch in enumerate(role):
    if a.s.leaf(ch):
     assert T[q,bit]==a.pa.T[q,bit] and a.leaf_safe(q,bit,ch,pref)
     local.add((q,bit));continue
    dest,used=a.edge(T,q,pref,bit)
    assert dest is not None and ch in groups[dest]
    local.update(used)
  r=dict(r);r['required_suffix_any']=[''];r['required_full_prefix_any']=ps
  r['protected_detour_rows']=[list(k)for k in sorted(local)]
  omitted.append({'state':q,'replacement':'exact finite-prefix guard','prefixes':len(ps)})
 r=dict(r);r['source_prefix']=next(p for p in paths[q]if a.s.subtree(tree,p)==role);kept.append(r)
(OWN/'k214-guards.json').write_text(json.dumps({'rows':kept,'omitted_now_direct':omitted},indent=2)+'\n')
s=(ROOT/'integration/allocate_pa196.py').read_text()
s=s.replace('from pathlib import Path','from pathlib import Path\nROOT=Path(r\"C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes\")')
s=s.replace('Path(__file__).resolve().parents[1]','ROOT')
s=s.replace('import sys\n','import sys\nsys.dont_write_bytecode=True\n')
s=s.replace("table=PA/'upstream'/'PA196'/'Table.lean'",'table=ROOT/\'emitter-sharing/unfold1305-214/candidate.native.tm\'')
s=s.replace("src=PA/'sites196.json'","src=PA/'pa-round2-0-0-h5swap.json'")
s=s.replace('T=dict(pa.T);old=pa.tree;new=s.tree(json.loads(a.source.read_text()))',"T=b.read_table(table.read_bytes().replace(b'#! start 74\\n',b'#! start 0\\n',1));old=s.tree(json.loads(src.read_text()));new=s.tree(json.loads(a.source.read_text()))")
s=s.replace('7204b25d70f0bc6fbc5fbb19d0ccdcb3fa88f9d63fa3610ca0b1c950617d34f9','cb95a219e1f4fd9fbd620fd1667312ef31975c24457adf23a01c45fa86aee8bb')
s=s.replace("guard_path=GUARDDIR/'pa196-complete-entry-guards.json'","guard_path=Path(__file__).parent/'k214-guards.json'")
s=s.replace('range(500,500+a.fresh)','range(2000,2000+a.fresh)')
(OWN/'allocate_k214.py').write_text(s)
print(json.dumps({'guards':len(kept),'omitted_now_direct':omitted,'allocator_sha256':hashlib.sha256(s.encode()).hexdigest(),'native_sha256':hashlib.sha256(raw).hexdigest()}))

