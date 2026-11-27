from pathlib import Path
import sys,json
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE));import trace_pa_bootstrap as tr
tr.rows=json.loads((HERE/'efa20-bootstrap-adapter.sites.json').read_text());tr.pathmap={r[0]:i for i,r in enumerate(tr.rows)}
T=tr.p.b.read_table((HERE/'allocation-bootstrap-adapter/cc2-corrected.native.tm').read_bytes().replace(b'#! start 74\n',b'#! start 0\n',1));q=74;h=0;tape=set();visits=[];stop=None
for n in range(100001):
 if q==84:
  f={'step':n,'head':h,**tr.frame(tape,h)};visits.append(f)
  if f.get('site')==83 and f.get('file_error')is None and len(f.get('physical_file',[]))>=9:stop=f;break
 if n==100000:break
 key=(q,int(h in tape))
 if key not in T:stop={'halt':q,'step':n};break
 w,d,q=T[key]
 if w:tape.add(h)
 else:tape.discard(h)
 h+=d
valid=[f for f in visits if f.get('file_error')is None and len(f.get('physical_file',[]))>=9]
r={'stop':stop,'steps':n,'root_visits':len(visits),'valid_frames':valid,'all_frames':visits};(HERE/'bootstrap-adapter-trace.json').write_text(json.dumps(r,indent=2)+'\n')
print('stop',json.dumps(stop));print('first',json.dumps([{k:f.get(k)for k in('step','site','path','gap_marker','logical_registers','file_error')}for f in valid[:20]]));print('last',json.dumps([{k:f.get(k)for k in('step','site','path','gap_marker','logical_registers','file_error')}for f in valid[-15:]]))
