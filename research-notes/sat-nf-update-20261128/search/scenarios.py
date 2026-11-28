import json,sys
from pathlib import Path
root=Path(__file__).resolve().parent
folder=Path(sys.argv[1]);sys.path.insert(0,str(folder.resolve()))
import producer_contracts as C
sites=json.loads((folder/'source.sites.json').read_bytes());edges=C.flow(sites)
def frame(path,regs,gap,spares,offset):
 text='1'+path+'0'*(gap-len(path))+'1'+''.join('0'+'1'*(regs[r]+2) for r in (2,8,1,4,3,7,0,5,6))+'01'*spares
 return [offset-1+i for i,x in enumerate(text) if x=='1']
dat=[]
for pc,mode,z in sorted(C.expected_domains(sites)):
 for fill in (0,2):
  a,b,d,w,g,s=C.shape(sites,edges,dict(pc=pc,mode=mode,zero=z))
  def vals(c):return [m-1+fill*int(var) for m,var in c]
  dat.append([pc,mode,int(z),frame(sites[pc][0],vals(a),55,30,24),frame(sites[d][0],vals(b),55+g,30+s,24-w) if d is not None else None,24-w])
(folder/'cases.json').write_text(json.dumps(dat,separators=(',',':')))

