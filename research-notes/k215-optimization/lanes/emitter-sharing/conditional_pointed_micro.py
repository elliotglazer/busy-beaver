from pathlib import Path
import sys,json,hashlib,time
HERE=Path(__file__).resolve().parent;CP=HERE.parent/'formula-encoding'/'conditional-pointed';sys.path.insert(0,str(CP));import price as p
E=p.e;OUT=HERE/'conditional-pointed-search';reports=[]
for base in ['pa-round2-0-0-h5swap.json','pa-round2-1-0-h5swap.json']:
 tree=E.s.tree(json.loads((p.PA/base).read_text()));g=E.s.graph_intervals(E.s.sites(tree))
 edits={(3763,3789):E.mac['F'],(3816,3871):None,(3924,3979):None}
 t=E.sp.apply_closed_splices(tree,edits);rows=E.s.sites(t);ng=E.s.graph_intervals(rows)
 assert ng==E.s.graph_arithmetic(rows)[0];p.mapped_binding(g,ng,3683,3979,180)
 parsed,_=E.parse(t,2746,3992);assert len(parsed)==1 and parsed[0][0]==p.proposed('a','b','c',True)
 control=E.s.tree(json.loads((CP/(Path(base).stem+'-pointed-commuted.json')).read_text()));assert E.flat(t)==E.flat(control);assert ng==E.s.graph_intervals(E.s.sites(control))
 data=E.s.compact(rows);fn=Path(base).stem+'-pointed-micro.json';(OUT/fn).write_bytes(data)
 r={'base':base,'file':fn,'metrics':E.s.metrics(t),'sha256':hashlib.sha256(data).hexdigest(),'ci1_tail_failures':[i for i,(q,o,a) in enumerate(rows) if o=='CI' and a==1 and q.endswith('000000')],'edits':[[a,b]for a,b in edits]};reports.append(r);print(json.dumps(r),flush=True)
(OUT/'micro-result.json').write_text(json.dumps(reports,indent=2)+'\n')
