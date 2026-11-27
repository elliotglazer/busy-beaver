"""Aggregate literal counts, hashes, and evidence levels for the Q packet."""
from pathlib import Path
import hashlib, json
ROOT=Path(__file__).resolve().parent
REF=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization')
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
trials=[]
for folder in sorted(ROOT.iterdir()):
    if not folder.is_dir() or not (folder/'allocation.json').exists(): continue
    a=json.loads((folder/'allocation.json').read_text())
    p=folder/'candidate.native.tm'
    record={'name':folder.name,'allocator_status':a['status'],'source_sha256':a['source_sha256']}
    if p.exists():
        rows={}
        for line in p.read_text().splitlines():
            if line.startswith('#'): continue
            q,b,w,d,t=line.split(); key=(int(q),int(b))
            assert key not in rows and d in ('L','R')
            rows[key]=(int(w),d,int(t))
        states={q for q,b in rows}
        assert len(rows)==2*len(states)
        assert all((q,b) in rows for q in states for b in (0,1))
        assert 254 not in states and 74 in states
        assert all(t in states or t==254 for w,d,t in rows.values())
        reach,pending={74},[74]
        while pending:
            q=pending.pop()
            for b in (0,1):
                t=rows[q,b][2]
                if t!=254 and t not in reach: reach.add(t); pending.append(t)
        assert reach==states and len(states)==a['states']
        record.update(working_states=len(states),rows=len(rows),reachable_states=len(reach),
            table_sha256=sha(p),full_runtime_checked=False,blank_startup_checked=False,
            decoder_prefix_pass=a['status']=='PREFIX_PASS')
    trials.append(record)
inputs=[
 REF/'review/q218-source-equivalence-accepted-20261119.json',
 REF/'review/q218-t-nonhalting-unprovability-accepted-20261119.json',
 REF/'review/q218-j35-blank-cut-accepted-20261119.json',
 REF/'review/q195-weak-base-nonhalting.json',
 REF/'lanes/q-machine/viable-alternative/q-full218/machine.tm',
 REF/'lanes/q-machine/viable-alternative/q-full218/source.sites.json',
 REF/'lanes/q-machine/viable-alternative/q218-cheap-labels-price.json',
 REF/'lanes/q-machine/viable-alternative/q218-labels-1p-2-1.sites.json',
 REF/'lanes/q-machine/viable-alternative/q218-labels-2p-2-1.sites.json',
 REF/'lanes/q-machine/viable-alternative/price_adjunction.py',
 REF/'lanes/formula-encoding/word_dp.py',
 REF/'lanes/integration/allocate_pa196.py',
 REF/'lanes/q-machine/pa-q-startup-protected-rows.json',
 REF/'lanes/integration/pra-proof-translation-technique-review/ordinary-q-functional-compiler/runtime-frontier-audit/physical-history-envelope/guarded-physical-hfs-envelope-v2.txt',
]
python=r'C:\Users\glaze\AppData\Local\Python\pythoncore-3.14-64\python.exe'
receipt={'status':'NO_IMPROVEMENT_NO_WEAK_BASE_IFF_PROMOTION',
 'best_existing_research_count':218,'best_new_synthesis_count':min(t['working_states'] for t in trials if 'working_states' in t),
 'ordinary_Q_B_internal_iff_proved':False,'B':'exact prior Q + I-Delta0 + Omega1',
 'kernel_verified':False,'runtime_replay_performed':False,'python':python,'trials':trials,
 'regrouping':json.loads((ROOT/'regroup-exact.json').read_text()),
 'state_bisimulation':json.loads((ROOT/'table-audit.json').read_text()),
 'pinned_inputs':[dict(path=str(p),sha256=sha(p),bytes=p.stat().st_size) for p in inputs],
 'local_files':[dict(path=p.name,sha256=sha(p),bytes=p.stat().st_size) for p in sorted(ROOT.iterdir()) if p.is_file() and p.name!='receipt.json'],
 'commands':[
  f'& "{python}" -B "{ROOT / "table_audit.py"}"',
  f'& "{python}" -B "{ROOT / "regroup_exact.py"}"',
  f'& "{python}" -B "{REF / "lanes/integration/allocate_pa196.py"}" --source SOURCE --output NEW_OUTPUT --engine "{REF / "lanes/q-machine/pa-q-startup-protected-rows.json"}" --fresh 64 --limit 15',
 ],
 'notes':['Use fresh output directories; existing allocation directories are retained.','baseline-relax16 used --relax 16; fresh38 variants used --fresh 38.','Widths 2 and 3 have identical regenerated source.','All state counts are physical rows/2 and reachable-control-state counts, excluding halt.']}
(ROOT/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({'receipt':str(ROOT/'receipt.json'),'sha256':sha(ROOT/'receipt.json'),'trials':trials,'best':receipt['best_new_synthesis_count']}))
