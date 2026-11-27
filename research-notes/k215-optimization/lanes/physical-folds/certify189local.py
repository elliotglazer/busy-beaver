from inspect_new_fold import *
T=dict(e.T);T[156,0]=(0,1,129)
checks=[]
for previous,current in ((0,0),(1,0),(0,1),(1,1)):
 tape={-1:previous,0:current};before=dict(tape);q=189;h=0;path=[]
 while h!=1:
  assert h in tape and len(path)<4
  path.append([q,h,tape[h]])
  w,d,q=T[q,tape[h]];tape[h]=w;h+=d
 assert tape==before
 assert q==(149 if current==0 else 189 if previous==0 else 150)
 checks.append({'previous':previous,'current':current,'trace':path,'final_state':q,'final_head':h,'tape_unchanged':True})
r={'source':'old-nks-control-0.json','source_sha256':'e03191f194c7eb7c0253414f9d8e0eb865076ddec7abca71d9045ba727c1038b','patch':[156,0,0,1,129],'required_provider_row':[129,1,1,1,189],'folded_state':189,'A132_prefixes':np[A],'B80_prefixes':np[B],'B80_bad_zero_prefixes':[p for p in np[B]if p.endswith('0')],'local_blocks':checks,'status':'LOCAL_BLOCKS_PASS_NOT_ALLOCATED','caveats':['Provider129 must retain its 1-row, consuming a freed-state allocation constraint.','B80 occurrence with preceding0 cannot use state189; it needs another entry or source reassociation.','No214-state table produced.']}
(HERE/'fold189-local-certificate.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
