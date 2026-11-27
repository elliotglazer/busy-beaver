from pathlib import Path
import sys,json,hashlib,collections
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE.parent/'formula-encoding/pa196-backend'))
import baseline as p
rows=p.rows;pathmap={r[0]:i for i,r in enumerate(rows)};physical=[6,2,0,4,3,7,8,5,1]
def frame(tape,h):
 relative={i-h for i in tape};left=sorted(i for i in relative if i<0)
 path='';site=None
 for i in range(64):
  path+=str(int(i in relative))
  if path in pathmap:site=pathmap[path];break
 if site is None:return {'left':left,'source':'UNDECODED','relative_ones':sorted(relative)}
 k=len(path)
 while k not in relative and k<=max(relative,default=0)+1:k+=1
 marker=k;vals=[];bad=None;k+=1
 while k<=max(relative,default=0):
  if k in relative:bad=['separator',k];break
  k+=1;v=0
  while k in relative:v+=1;k+=1
  if v==0:bad=['empty_unary',k];break
  vals.append(v-1)
 return {'left':left,'site':site,'path':path,'op':rows[site][1:],'gap_marker':marker,'physical_file':vals,'logical_registers':[vals[i]for i in physical]if len(vals)>=9 else None,'file_error':bad,'relative_ones':sorted(relative)}

def main():
 T=p.T;candidate=p.b.read_table((HERE/'efa20-cc2-corrected.native.tm').read_bytes().replace(b'#! start 74\n',b'#! start 0\n',1));q=74;h=0;tape=set();visits=[];firstdiff=None;used=collections.Counter()
 for step in range(58155):
  if q==84:
   v={'step':step,'head':h,**frame(tape,h)};visits.append(v)
  if step==58154:break
  key=(q,int(h in tape));used[key]+=1
  if firstdiff is None and candidate.get(key)!=T[key]:firstdiff={'step':step,'row':list(key),'PA_action':T[key],'EFA_action':candidate.get(key),'head':h,'relative_ones':sorted(i-h for i in tape),'last_root':visits[-1]if visits else None}
  w,d,q=T[key]
  if w:tape.add(h)
  else:tape.discard(h)
  h+=d
 assert q==84
 result={'pin':'PA196407cdc356f6b586635e71ac92be394255f4bfea4','total_steps':58154,'root_visits':len(visits),'valid_frames':sum(v['left']==[-1]and v.get('file_error')is None for v in visits),'source_sites':sorted({v['site']for v in visits if 'site'in v}),'first_candidate_divergence':firstdiff,'first_root':visits[0],'final_root':visits[-1],'root_frames':visits,'used_rows':[[*k,n]for k,n in sorted(used.items())]}
 (HERE/'pa-bootstrap-trace.json').write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps({k:v for k,v in result.items()if k not in('root_frames','used_rows')}))
 print('initial',json.dumps([{k:v[k]for k in('step','site','path','gap_marker','physical_file','logical_registers','file_error')if k in v}for v in visits[:15]]))
 print('final',json.dumps([{k:v[k]for k in('step','site','path','gap_marker','physical_file','logical_registers','file_error')if k in v}for v in visits[-10:]]))
if __name__=='__main__':main()
