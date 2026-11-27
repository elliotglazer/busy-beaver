from pathlib import Path
import sys,json,hashlib,argparse
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE.parent/'formula-encoding/pa196-backend'))
import baseline as p
ap=argparse.ArgumentParser();ap.add_argument('--allocation',type=Path,required=True);ap.add_argument('--source',type=Path,required=True);a=ap.parse_args()
mp=json.loads((a.allocation/'prefix-map.json').read_text());rows=json.loads(a.source.read_text());raw=(a.allocation/'candidate.native.tm').read_bytes();T=p.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n',1));uses={}
for i,(path,op,arg)in enumerate(rows):uses.setdefault((mp[path[:-1]],int(path[-1])),[]).append((i,path,op,arg))
patch=[]
for k,us in uses.items():
 if k[1]==1 and T[k]==(0,-1,16)and all(op=='CC'and arg==2 and path.endswith('101')for i,path,op,arg in us):
  T[k]=(0,-1,10);patch.append({'row':list(k),'old_action':[0,-1,16],'new_action':[0,-1,10],'source_uses':us})
out=a.allocation/'cc2-corrected.native.tm';out.write_bytes(p.b.table_bytes(T,start=74))
(a.allocation/'cc2-repair.json').write_text(json.dumps({'patches':patch,'source_sha256':hashlib.sha256(a.source.read_bytes()).hexdigest(),'table_sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'scope':'Original PA q108/1 action at uniform101 continuation suffix; mandatory full source/startup replay follows.'},indent=2)+'\n');print(json.dumps({'rows':len(patch),'uses':sum(len(x['source_uses'])for x in patch)}))
