from pathlib import Path
import sys,json,hashlib,datetime
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parent.parent
sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
base=e.tree;tokens=e.tokenize(base,503,2258);bounds={503,2258}|{i for _,i,j in tokens}|{j for _,i,j in tokens};seen=set();bad=[];slots=[]
def token_at(i):return [{'token':t,'start':a,'end':b,'offset':i-a}for t,a,b in tokens if a<i<b]
def walk(q,p='',lo=0,inside=False):
 hi=lo+e.sp.size(q);contained=503<=lo and hi<=2258
 if contained and not inside:slots.append({'path':p,'lo':lo,'hi':hi,'start_cut_token':token_at(lo),'end_cut_token':token_at(hi)})
 if contained and not e.s.leaf(q) and q not in seen and e.s.boundary(q)==(0,0,False)and(lo not in bounds or hi not in bounds):
  seen.add(q);bad.append({'path':p,'lo':lo,'hi':hi,'leaves':hi-lo,'start_aligned':lo in bounds,'end_aligned':hi in bounds,'named_nodes':[n for n,t in e.N.items()if t==q]})
 if not e.s.leaf(q):walk(q[0],p+'0',lo,contained);walk(q[1],p+'1',lo+e.sp.size(q[0]),contained)
walk(base)
r={'timestamp_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'original_source_sha256':hashlib.sha256(e.s.compact(e.s.sites(base))).hexdigest(),'macro_token_count':len(tokens),'original_slots':slots,'off_macro_closed_subtrees':sorted(bad,key=lambda x:-x['leaves']),'count':len(bad),'minimal_enclosing_closed_node':{'path':'1010100110010','lo':145,'hi':2826},'diagnosis':['Replacing nine slots by one serial expression changes their ancestor framing, even if the slot contents are unchanged.','Macro-only atoms cannot reconstruct closed subtrees beginning or ending inside a formula constructor.','Keeping original attachment paths plus using every original closed fragment restores exact source identity.']}
(H/'fragment-inventory.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({'count':len(bad),'slots':len(slots)}))

