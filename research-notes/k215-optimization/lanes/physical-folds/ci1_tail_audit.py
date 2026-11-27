from pathlib import Path
import json,sys,hashlib
P=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization\lanes\physical-folds');sys.path.insert(0,str(P.parent/'formula-encoding/pa196-backend'))
import baseline as pa, runtime_footprint as rt
OUT=P/'ci1-tail-audit';OUT.mkdir(exist_ok=True)
def snapshot(st):return [st[0],st[1],rt.norm(st[2]),rt.norm(st[3])]
def trace(source,table,i):
 rows=json.loads(source.read_text());path,op,arg=rows[i];tree=pa.s.tree(rows);T=pa.b.read_table(table.read_bytes().replace(b'#! start 74\n',b'#! start 0\n',1));pa.T=T
 groups,ps=pa.b.decoder_map(T,tree);parents={p:q for q,z in ps.items()for p in z};cfg=pa.s.graph_intervals(rows);dest=rows[cfg[i][1][0]][0]
 targets=[rt.norm(tuple(rt.BIT(int(x))for x in dest)+(rt.RUN(0,1,48+e-len(dest)),rt.BIT(1),rt.BOX(('plain',('inc',rt.physical[arg])))))for e in range(5)]
 st=(84,False,(rt.BIT(1),),tuple(rt.BIT(int(x))for x in path)+(rt.RUN(0,1,48-len(path)),rt.BIT(1),rt.BOX(rt.NONE)));states=[];events=[];status='FUEL'
 for tick in range(3000):
  if tick and st[:2]==(84,False) and rt.normL(st[2])==rt.normL((rt.BIT(1),)) and rt.norm(st[3]) in targets:status='PASS';break
  reads=[];old=st
  try:st,m=rt.step(st,None,reads)
  except Exception as e:status='FAIL';states.append({'tick':tick,'before':snapshot(old),'error':repr(e)});break
  rec={'tick':tick,'before':snapshot(old),'read_rows':reads,'moved':m,'after':snapshot(st)};states.append(rec)
  if old[3] and old[3][0][0]=='x' and not old[1]:events.append(rec)
 return {'source':str(source),'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'table':str(table),'table_sha256':hashlib.sha256(table.read_bytes()).hexdigest(),'site':i,'path':path,'opcode':[op,arg],'parent':parents[path[:-1]],'entry_action':T[parents[path[:-1]],int(path[-1])],'status':status,'trace':states,'box_events':events}
for name,src,table in [('accepted',P.parent/'formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json',P.parent/'emitter-sharing/unfold1305-214/candidate.native.tm'),('failing',P/'plateau-layout2/beam-promising-0.json',P.parent/'emitter-sharing/beam195-0-unfolded/candidate.native.tm')]:
 d=trace(src,table,1988);(OUT/(name+'-full-trace.json')).write_text(json.dumps(d,indent=2)+'\n');print(name,d['path'],d['parent'],d['entry_action'],d['status'],'ticks',len(d['trace']),'events',[(x['tick'],x['before'][0],x['before'][3],x['after'][0])for x in d['box_events']]);print('entry onward rows',[(x['tick'],x['read_rows'])for x in d['trace']if x.get('read_rows')][-60:])
