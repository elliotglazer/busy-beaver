from pathlib import Path
import json,hashlib,sys
HERE=Path(__file__).resolve().parent;L=HERE.parents[1]
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as b
P=HERE/'context-532-538-0-555';native=P/'candidate.native.tm';source=L/'q-machine/binary-formula-n.sites.json'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
T=b.b.read_table(native.read_bytes().replace(b'#! start 74\n',b'#! start 0\n'))
ref=json.loads((L/'q-machine/binary-formula-n-allocation/startup.json').read_text());q,h,tape,used=74,0,set(),set()
for _ in range(ref['steps']):
 key=q,int(h in tape);used.add(key);w,d,q=T[key]
 if w:tape.add(h)
 else:tape.discard(h)
 h+=d
f=ref['final_frame'];relative=sorted(i-h for i in tape)
assert(q,h)==(84,-2) and relative==f['relative_ones'] and sorted(used)==[tuple(x)for x in ref['used_rows']]
rows=json.loads(source.read_text());assert rows[50][0]==f['path']
right=[int(x)for x in f['path']]+[0]*(77-len(f['path']))+[1]
for v in f['physical_file']:right += [0]+[1]*(v+1)
assert relative==sorted({-1}|{i for i,x in enumerate(right)if x})
bits=''.join(str(int(i in relative))for i in range(77));assert[i for i,(p,_,_)in enumerate(rows)if bits.startswith(p)]==[50]
r={'status':'PASS_EXACT_FOLD_CANDIDATE_BLANK_STARTUP','source_sha256':sha(source),'table_sha256':sha(native),'steps':ref['steps'],'native_start':74,'native_root':q,'head':h,'final_frame':f,'used_rows':sorted(used),'no_prior_AX_execution_preserved_by_same_startup_rows':True,'reference_startup_sha256':sha(L/'q-machine/binary-formula-n-allocation/startup.json'),'scope':'Fresh candidate replay to the identical fully parsed source frame; preserved source and every startup action transfer the prior no-earlier-AX fact.'}
(P/'startup.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items()if k not in('final_frame','used_rows')}))
