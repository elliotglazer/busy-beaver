from pathlib import Path
import sys,hashlib,json
HERE=Path(__file__).resolve().parent
source=HERE.parent/'integration/allocate_pa196.py'
code=source.read_text()
needle=' domains={n:set(pool)for n in newnodes};reqs={}'
assert code.count(needle)==1
code=code.replace(needle," defaults[(('CI',6),1)]=(1,1,13)\n leafacts[(('CI',6),1)][(1,1,13)]+=1\n"+needle)
ns={'__name__':'__main__','__file__':str(source)}
exec(compile(code,str(source),'exec'),ns)
out=Path(sys.argv[sys.argv.index('--output')+1])/'allocation.json'
r=json.loads(out.read_text());r['efa_adapter']={'path':str(Path(__file__)),'sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'upstream_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'experimental_entry':{'opcode':['CI',6],'read':1,'action':[1,1,13]},'scope':'Entry has no PA donor at this polarity; mandatory complete source/runtime/startup replay required. Original donor audit remains unweakened.'};out.write_text(json.dumps(r,indent=2)+'\n')
