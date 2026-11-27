from pathlib import Path
exec((Path(__file__).parent/'rotation_search.py').read_text(encoding='utf-8-sig').split('start=time.monotonic();new,hist=')[0])
reports=[]
for kind in ['safe-negative','positive']:
 source=HERE.parent/'formula-encoding'/'pa196-backend'/f'pa-k-{kind}.json'
 raw=source.read_bytes();rows=json.loads(raw);t=s.tree(rows);N=[];intern={};boundary.cache_clear();bounds.cache_clear();root=convert(t)
 started=time.monotonic();new,hist=runs(root,30);rr=expand(new)
 assert [r[1:]for r in rr]==[r[1:]for r in rows]
 assert s.graph_arithmetic(rr)[0]==s.graph_intervals(rr)==s.graph_intervals(rows)
 report={'kind':kind,'baseline':stats(root),'final':stats(new),'history':hist,'same_word_and_full_cfg':True,'seconds':time.monotonic()-started}
 if new!=root:
  out=HERE/f'pa-greedy-{kind}.json';data=s.compact(rr);out.write_bytes(data);report.update(source=out.name,sha256=hashlib.sha256(data).hexdigest())
 reports.append(report)
print(json.dumps(reports,indent=2));(HERE/'pa-greedy-result.json').write_text(json.dumps(reports,indent=2)+'\n')
