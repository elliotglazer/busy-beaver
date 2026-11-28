from zschema import *
from nativecut import emit
import json,sys
def search(mode,seeds):
    ast=term(mode);word=assemble(ast);symbolic(word,ast)
    best=HERE/'results';best.mkdir(exist_ok=True)
    file=best/(mode+'.json');score=json.loads(file.read_bytes())['states'] if file.exists() else 99999
    top=[]
    for layout in seeds:
        try:
            raw,expected=emit(word,layout,mode);_,size=export(raw)
            top.append((size,layout))
        except (ValueError,StopIteration,AssertionError):continue
    print(mode,'word',len(word),'layouts',len(top),flush=True)
    for size,layout in sorted(top,key=lambda v:v[0])[:3]:
        raw,expected=emit(word,layout,mode)
        windows,live=replay(raw,expected);steps=blank(raw);mask=live_arms(raw,live,steps)
        for seed in range(9):
            table,proj=fold(raw,mask,seed);n=len(table.splitlines())//2
            if n>=score:continue
            score=n
            meta=dict(mode=mode,states=n,sha256=digest(table),layout=layout,fold_seed=seed,untrimmed=size,program_operations=len(word),source_sites=len(expected),checked_windows=windows,startup_steps=steps,covered_rows=len(mask))
            (best/(mode+'.tm')).write_bytes(table)
            (best/(mode+'-map.json')).write_bytes(json.dumps(dict(rows=sorted(mask),projection=proj),separators=(',',':')).encode())
            file.write_bytes((json.dumps(meta,indent=2)+'\n').encode())
    print(mode,'best',score,flush=True)
if __name__=='__main__':search(sys.argv[1],['balanced']+list(range(int(sys.argv[2]),int(sys.argv[3]))))
