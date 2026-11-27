from pathlib import Path
import sys,json,hashlib
HERE=Path(__file__).resolve().parent;P=HERE.parent;sys.path[:0]=[str(P/'formula-encoding/pa196-backend'),str(P/'integration')]
import baseline as e
source=P/'physical-folds/plateau-layout2/beam-promising-0.json';parent=HERE/'allocated-beam195-0/candidate.native.tm';raw=parent.read_bytes();T=e.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n'));tree=e.s.tree(json.loads(source.read_text()));oldgroups,oldpaths=e.b.decoder_map(T,tree);oldq={p:q for q,ps in oldpaths.items()for p in ps};N=dict(T)
patches={(1305,0):(0,1,98),(1305,1):(1,1,1307),(1316,1):(1,1,1339),(1339,0):(0,1,1314),(1339,1):(1,1,1307),(1355,0):(0,1,12),(1355,1):(1,1,1322)}
changed=[{'q':q,'read':b,'old':T[q,b],'new':act}for(q,b),act in patches.items()if T[q,b]!=act];N.update(patches)
reach={74};todo=[74]
for q in todo:
 for b in(0,1):
  z=N[q,b][2]
  if z!=254 and z not in reach:reach.add(z);todo.append(z)
removed=sorted({q for q,b in N}-reach);N={k:v for k,v in N.items()if k[0]in reach}
engine=json.loads((P/'physical-folds/pa196-normalized-runtime-rows.json').read_text());erows=engine.get('rows',engine.get('protected_rows'));assert all(N[r['q'],r['read']]==(r['write'],r['direction'],r['target'])for r in erows)
boxes=json.loads((e.HERE/'native-box-protected-rows.json').read_text())['rows'];assert all(N[r['q'],r['read']]==(r['write'],r['direction'],r['target'])for r in boxes)
groups,paths=e.b.decoder_map(N,tree);newq={p:q for q,ps in paths.items()for p in ps}
for p,q in oldq.items():
 node=e.s.subtree(tree,p);expected=1339 if q==1305 and e.sp.size(node)==202 else q
 assert newq[p]==expected,(p,q,newq[p])
 for bit,ch in enumerate(node):
  if e.s.leaf(ch):assert N[expected,bit]==T[q,bit],('leaf-entry changed',p,q,bit)
out=HERE/'beam195-0-unfolded';out.mkdir(exist_ok=False);data=e.b.table_bytes(N,start=74);(out/'candidate.native.tm').write_bytes(data)
receipt={'status':'EXACT_PREFIX_AND_LEAF_ENTRY_PASS','scope':'Candidate only until full symbolic runtime and blank-startup replay.','source':str(source),'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'parent':str(parent),'parent_sha256':hashlib.sha256(raw).hexdigest(),'table_sha256':hashlib.sha256(data).hexdigest(),'working_states':len(reach),'patches':changed,'removed_states':removed,'preserved_prefixes':len(oldq),'all_leaf_entry_actions_unchanged':True,'all_protected_runtime_rows_unchanged':True,'all_native_box_rows_unchanged':True,'decoder_states':len(groups),'context_alias_savings':sum(len(ns)-1 for ns in groups.values()),'nondecoder_states':len(reach-set(groups))};(out/'patch-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt),flush=True)
