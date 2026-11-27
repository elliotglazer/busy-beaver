from pathlib import Path
import json,hashlib
import rules as r
def tok(t):
    if isinstance(t,r.Pair):return [1]+tok(t.l)+tok(t.r)
    return [t]
spec={'rules':[{'name':n,'head':tok(h),'premises':[tok(p)for p in ps]}for n,h,ps in r.rules],'goal':tok(r.D(r.false))}
assert len(set(x['name']for x in spec['rules']))==len(spec['rules'])
assert max(len(r.variables(h,*ps))for _,h,ps in r.rules)<=8
raw=json.dumps(spec,separators=(',',':'))+'\n'
out=Path(__file__).resolve().parent/'rom/spec.json';out.write_bytes(raw.replace('\n','\r\n').encode('ascii'))
report={'rules':len(spec['rules']),'max_variables':max(len(r.variables(h,*ps))for _,h,ps in r.rules),'constructors':r.names,'goal':spec['goal'],'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'canonical_lf_sha256':hashlib.sha256(raw.encode('ascii')).hexdigest(),'physical_encoding':'ASCII, explicit CRLF line ending'}
(out.parent/'spec-receipt.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:v for k,v in report.items()if k not in ['constructors','goal']}))
