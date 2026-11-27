"""Bounded source/evidence inventory only; no Lean, network, or TM execution."""
from pathlib import Path
import json,hashlib,time,re
ROOT=Path(__file__).resolve().parents[5]
OUT=Path(__file__).resolve().parent

def main():
 t=time.perf_counter(); pins={}
 def read(p):
  b=(ROOT/p).read_bytes(); assert len(b)<3*1024*1024,p
  pins[p]={'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
  return b.decode('utf-8-sig')
 def obj(p):return json.loads(read(p))
 base='lanes/champion-lean-build/'
 q='lanes/q-machine/viable-alternative/'
 m='lanes/bb196-lean-build/pa196/M6/'
 expected={
 base+'project/Q218/Coverage64/Assembly.lean':'1c404b1cb5b82cb5bb60182dce37ef50752c637aaca9378569bff9e862fea982',
 base+'project/Q218/CheckCoverage64.lean':'8e9959c414cbef5aaa210161323e8a883b84a5283bdb923aaedf4ca2a0a9f249',
 base+'project/Q218/Program.lean':'1157bf1604ef8d07ce2ae3156a2afe7617b4af84e235444c79bcbe2a34b0a58b',
 base+'project/Q218/Table.lean':'a00853be8cac15f4cabeec614c90794a22e0b0519ea0537d1f68604baa421824',
 base+'project/Q218/Frame64ControlPacket.lean':'83d3d8140a737a17fe2cf37eed500d38a17f122fcf40cd5360d250ff054ebcb6',
 q+'q-full218/startup.json':'9df835511917b42e3ca15eadeedf724e4d3ea1557527f9de92759f5fa993b3d6',
 q+'q-full218/source.sites.json':'70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd',
 q+'q-full218/machine.native.tm':'c9f62f6f88158b5c64a40d0b699f9313e19ea14a9c81e6a85f74502088970b8f'}
 texts={k:read(k) for k in expected}
 for k,v in expected.items():assert pins[k]['sha256']==v,k
 for f in ['Source/Semantics.lean','Source/CyclicDriver.lean','Source/CyclicDeterminism.lean','Source/PhysicalRegisters.lean','Source/FileInvariant.lean','Source/RootFrame.lean','Source/Enumeration.lean','PositiveInvariant.lean','Zip.lean','Runtime.lean']:read(m+f)
 for f in ['project/Q218/PaddedFrame.lean','project/Q218/Coverage64/AssemblyAudit.lean','generate_q218_coverage_chunk.py','remote_next_lemmas39.py']:read(base+f)
 for f in ['q218-global-transfer-startup-next-obligation.txt','q218-packed-proof-to-search-growth.txt','q218-bounded-command-word-construction.txt','q218-uniform-selector-correctness.txt','positive-native-compiler-q218-transfer.txt','q218_coverage_queue.py']:read(q+f)
 read('lanes/integration/pra-ordinary-q-root-composition/root-composition-v2.txt')
 assembly=texts[base+'project/Q218/Coverage64/Assembly.lean']
 assert '(left :' in assembly and '(right :' in assembly and '(covered :' in assembly
 chunks=[]; evidence=[]
 for batch,lo,hi in [(29,0,8),(30,8,14)]:
  path=base+f'next-lemmas{batch}-results.json';rows=obj(path)
  stem=f'Q218/Coverage64/Chunk{lo:04}_{hi:04}'
  selected=[next(x for x in rows if x['name']==stem+s) for s in ['.lean','Audit.lean']]
  for x in selected:
   assert x['pass'];read(base+'project/'+x['name']);assert pins[base+'project/'+x['name']]['sha256']==x['sha256']
   assert 'sorryAx' not in x.get('log','')
  chunks.append({'start':lo,'stop':hi,'batch':batch,'checks':[{k:x[k] for k in ['name','sha256','pass']} for x in selected]})
  evidence.append({'file':path,'interval':[lo,hi],'kind':'matching-local-source-and-build-audit-log'})
 bad=obj(base+'next-lemmas28-results.json')
 assert any(not x['pass'] and 'Chunk0000_0008.lean' in x['name'] for x in bad)
 pilotpath=base+'next-lemmas32-complete.json';pilot=obj(pilotpath)['pilot'];assert pilot['pass']
 assert [(x['start'],x['stop']) for x in pilot['chunks']]==[(14,22),(22,30),(30,38),(38,46)]
 for x in pilot['chunks']:
  assert x['pass'] and len(x['checks'])==2 and all(c['pass'] for c in x['checks'])
  assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in x['axioms'].values())
  chunks.append({'start':x['start'],'stop':x['stop'],'batch':32,'checks':x['checks'],'manifest_sha256':x['manifest_sha256']})
 evidence.append({'file':pilotpath,'interval':[14,46],'kind':'full-pilot-receipts-with-per-export-axiom-records'})
 full=obj(base+'next-lemmas34-original-full-results.json')['queue']['chunks']
 for batch,lo,hi in [(34,46,430),(39,430,942),(42,942,1454),(43,1454,1966),(51,1966,2478),(52,2478,2990),(53,2990,3502)]:
  path=base+f'next-lemmas{batch}-results-retrieved.json';queue=obj(path)['queue'];cs=queue['chunks'];assert queue['pass'] and len(cs)==64
  cursor=lo
  for j,x in enumerate(cs):
   assert x['start']==cursor and x['stop']>cursor and x['pass'];cursor=x['stop']
   assert len(x['checks'])==2 and all(c['pass'] for c in x['checks'])
   assert all(set(k.split(','))<={'propext','Classical.choice','Quot.sound'} for k in x['axiom_counts'])
   assert re.fullmatch('[0-9a-f]{64}',x['full_record_sha256'])
   if batch==34:
    assert hashlib.sha256(json.dumps(full[j],sort_keys=True,separators=(',',':')).encode()).hexdigest()==x['full_record_sha256']
    assert full[j]['pass'] and all(c['pass'] for c in full[j]['checks'])
   chunks.append(dict(x,batch=batch))
  assert cursor==hi
  evidence.append({'file':path,'interval':[lo,hi],'kind':'compact-build-audit-receipts','full-records-locally-crosschecked':batch==34})
 assert len(chunks)==454
 cursor=0
 for x in chunks:assert x['start']==cursor;cursor=x['stop']
 assert cursor==3502
 rows=obj(base+'next-lemmas26-results.json')
 for suffix in ['.lean','Audit.lean']:
  name='Q218/Frame64ControlPacket'+suffix;x=next(x for x in rows if x['name']==name);assert x['pass']
  assert (pins[base+'project/'+name]['sha256'] if suffix=='.lean' else '09680d175cbca3c7eb818d717d03a525d12c411fdd857cde46ed7db8543bc470')==x['sha256']
  if suffix.startswith('Audit'):assert "'Q218.Frame64ControlPacket.covered4701' depends on axioms: [propext, Classical.choice, Quot.sound]" in x['log']
 rows=obj(base+'next-lemmas36-results-retrieved.json')['results']
 for suffix in ['.lean','Audit.lean']:
  name='Q218/Coverage64/Assembly'+suffix;x=next(x for x in rows if x['name']==name);assert x['pass'] and pins[base+'project/'+name]['sha256']==x['sha256']
 snapshots=obj(base+'next-lemmas65-results-retrieved.json')['coverage_snapshots']
 frame=obj(q+'q-full218/startup.json')['final_frame'];sites=obj(q+'q-full218/source.sites.json')
 assert frame['site']==50 and frame['path']=='1010100100000' and frame['gap_marker']==77
 assert sites[50]==[frame['path'],'CD',1]
 vs=[0,0,0,0,0,0,4,0,0]+[1]*57;assert vs==frame['physical_file'] and len(vs)==66
 assert [vs[i] for i in [6,2,0,4,3,7,8,5,1]]==frame['logical_registers']==[4]+[0]*8
 path=[int(b) for b in frame['path']];padding=frame['gap_marker']-64;assert padding==13
 tape=path+[0]*(padding+64-len(path))+[1]
 for n in vs:tape += [0]+[1]*(n+1)
 assert [-1]+[i for i,b in enumerate(tape) if b]==frame['relative_ones'] and len(tape)==271
 known=set(range(cursor))|{4701};missing=sorted(set(range(4702))-known);assert missing==list(range(3502,4701))
 negative_controls={'remove_first_chunk_breaks_contiguity':chunks[1]['start']!=0,'full_coverage_from_assembly_rejected':len(known)<4702,'zero_register_reset_rejected':frame['logical_registers']!=[0]*9,'padding_zero_rejected':frame['gap_marker']!=64,'truncate_spares_rejected':vs!=vs[:9]}
 assert all(negative_controls.values())
 result={'scope':'Source and retained-evidence inventory; no proof build, TM replay, remote access or final theorem acceptance','pins':pins,'evidence':evidence,'chunk_count':len(chunks),'known_ranges':[[0,3502],[4701,4702]],'missing_range':[3502,4701],'missing_site_count':1199,'assembly_conditional':True,'startup':{'site':50,'padding':13,'physical_fields':66,'logical_registers':[4]+[0]*8,'tape_cells_right':271,'saved_trace_steps':128704,'reachability_rechecked':False},'superseded_snapshots':snapshots,'negative_controls':negative_controls,'seconds':time.perf_counter()-t}
 for name,data in [('coverage-receipt-index.json',chunks),('runtime-frontier-check.json',result)]:
  raw=(json.dumps(data,indent=2,ensure_ascii=True)+'\n').encode();assert len(raw)<3*1024*1024
  dest=OUT/name
  if dest.exists():
   saved=json.loads(dest.read_text(encoding='utf8'))
   if isinstance(saved,dict):
    saved.pop('seconds',None); compare=dict(data);compare.pop('seconds',None)
   else: compare=data
   assert saved==compare, 'Saved receipt differs: '+name
  else:
   with dest.open('xb') as f:f.write(raw)
 print(json.dumps({'pass':True,'seconds':result['seconds'],'chunk_count':len(chunks),'missing_sites':len(missing),'outputs':{name:hashlib.sha256((OUT/name).read_bytes()).hexdigest() for name in ['coverage-receipt-index.json','runtime-frontier-check.json']}},ensure_ascii=True))
if __name__=='__main__':main()
