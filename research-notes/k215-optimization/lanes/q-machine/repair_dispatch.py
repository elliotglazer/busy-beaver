"""Bounded comparison of published continue entries at two new source paths."""
from pathlib import Path
import sys,json
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'formula-encoding/pa196-backend'))
import baseline as pa
import runtime_footprint as rt
folder=Path(__file__).parent/'pa-allocated-padded2'
T=pa.b.read_table((folder/'candidate.native.tm').read_bytes().replace(b'#! start 74\n',b'#! start 0\n',1))
sites=json.loads((Path(__file__).parent/'q-pa-source.sites.json').read_text());cfg=pa.s.graph_intervals(sites)
indices=[3086,3194]
pa.T=T

def check(i):
 path,op,arg=sites[i]
 dest=sites[cfg[i][1][0]][0]
 targets={rt.norm(tuple(rt.BIT(int(x))for x in dest)+(rt.RUN(0,1,48+extra-len(dest)),rt.BIT(1),rt.BOX(rt.NONE)))for extra in range(5)}
 state=(84,False,(rt.BIT(1),),tuple(rt.BIT(int(x))for x in path)+(rt.RUN(0,1,48-len(path)),rt.BIT(1),rt.BOX(rt.NONE)))
 moved=False
 for tick in range(3000):
  if moved and state[:2]==(84,False) and rt.normL(state[2])==rt.normL((rt.BIT(1),)) and rt.norm(state[3]) in targets:return tick
  state,change=rt.step(state,None,[]);moved|=change
 raise ValueError('fuel')
answers=[]
for act in [(0,-1,10),(1,-1,81),(0,-1,16),(1,-1,130),(1,-1,31)]:
 T[301,1]=act
 try:result=[check(i)for i in indices];answers.append([act,result])
 except Exception:pass
assert answers,answers
print(json.dumps(answers))
T[301,1]=tuple(answers[0][0])
(folder/'repaired.native.tm').write_bytes(pa.b.table_bytes(T,start=74))
(folder/'repair.json').write_text(json.dumps({'scope':'Bounded exact symbolic check of two changed primitive interfaces; full replay follows','row':[301,1],'before':[0,-1,16],'after':answers[0][0],'passing_choices':answers},indent=2)+'\n')
