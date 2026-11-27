"""Reproducible observed-row quotient candidate. Full runtime replay required."""
from pathlib import Path
import argparse,sys,json,hashlib
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'formula-encoding'/'pa196-backend'))
import baseline as pa

def sha(raw):return hashlib.sha256(raw).hexdigest()
def exact_classes(T):
 qs=sorted({q for q,b in T});part={q:0 for q in qs};part[254]=1
 while True:
  sigs={};new={}
  for q in qs+[254]:
   sig=None if q==254 else tuple((w,d,part[z])for w,d,z in(T[q,0],T[q,1]))
   new[q]=sigs.setdefault(sig,len(sigs))
  if len(set(new.values()))==len(set(part.values())):break
  part=new
 groups={}
 for q,k in new.items():groups.setdefault(k,[]).append(q)
 return [g for g in groups.values()if len(g)>1]

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--table',type=Path,required=True);ap.add_argument('--coverage',type=Path,required=True);ap.add_argument('--output',type=Path,required=True);ap.add_argument('--merge',action='append',required=True);a=ap.parse_args()
 raw=a.table.read_bytes();r=json.loads(a.coverage.read_text());assert r['status']=='PASS'and r['table_sha256']==sha(raw)
 assert raw.startswith(b'#! start 74\n');T=pa.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n',1));used=set(map(tuple,r['coverage']['read_rows']))
 mapping=dict(tuple(map(int,x.split(':')))for x in a.merge);assert not(set(mapping)&{74,84,254});assert not(set(mapping)&set(mapping.values()))
 rep=lambda q:mapping.get(q,q)
 N={}
 for(q,b),(w,d,z)in T.items():
  if q not in mapping:N[q,b]=(w,d,rep(z))
 for(q,b)in used:
  w,d,z=T[q,b];row=(w,d,rep(z));key=(rep(q),b)
  if (rep(q),b)in used:assert N[key]==row,('incompatible observed row',q,b)
  else:N[key]=row
 for(q,b)in used:
  w,d,z=T[q,b];assert N[rep(q),b]==(w,d,rep(z))
 box=json.loads((pa.HERE/'native-box-protected-rows.json').read_text())['rows']
 assert all(N[x['q'],x['read']]==(x['write'],x['direction'],x['target'])for x in box)
 reach={74};todo=[74]
 for q in todo:
  for b in(0,1):
   z=N[q,b][2]
   if z!=254 and z not in reach:reach.add(z);todo.append(z)
 N={k:v for k,v in N.items()if k[0]in reach};out=pa.b.table_bytes(N,start=74)
 report={'scope':'Quotient preserves all recorded symbolic/startup transitions plus exact native box rows. Candidate only until complete runtime replay; not a kernel certificate.','parent_sha256':sha(raw),'coverage_sha256':sha(a.coverage.read_bytes()),'generator_sha256':sha(Path(__file__).read_bytes()),'merges':mapping,'preserved_read_rows':len(used),'states':len(reach),'sha256':sha(out),'nontrivial_exact_classes':exact_classes(N)}
 a.output.mkdir(exist_ok=False);(a.output/'candidate.native.tm').write_bytes(out);(a.output/'merge.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
if __name__=='__main__':main()
