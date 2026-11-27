from search_decoder import *
T=read(PA);q,h=START,0;tape=set();used=set()
for _ in range(58154):
    b=int(h in tape);used.add((q,b));w,d,q=T[q,b]
    if w:tape.add(h)
    else:tape.discard(h)
    h+=d
assert q==ENTRY
boxpath=PA.parent/'native-box-protected-rows.json';box=json.loads(boxpath.read_text())
used|={(r['q'],r['read']) for r in box['rows']}
region=region_of(T);used|={k for k in T if k[0] not in region}
out={'scope':'All original blank-startup reads, original nondecoder rows, native arithmetic boxes; synthesis filter only.','source_sha256':hashlib.sha256(PA.read_bytes()).hexdigest(),'rows':[{'q':q,'read':b,'write':T[q,b][0],'direction':T[q,b][1],'target':T[q,b][2]} for q,b in sorted(used)],'startup_final':{'state':q,'head':h,'ones':len(tape)},'failures':[]}
(ROOT/'startup-engine.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'protected_rows':len(used),'total':len(T)}))
