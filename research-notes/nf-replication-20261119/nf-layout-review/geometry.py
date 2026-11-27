from pathlib import Path
import json,sys,re,hashlib
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root))
import phase_search as p
tp=root/sys.argv[1];sp=root/sys.argv[2]
sites=json.loads(sp.read_bytes());paths=[x[0] for x in sites];P=set(paths)
assert len(P)==len(sites) and paths==sorted(P) and sum(2**(max(map(len,P))-len(s)) for s in P)==2**max(map(len,P)) and all(not any(s[:j] in P for j in range(len(s))) for s in P)
def edges(path):
    return {(q,int(b)):(int(w),d,z) for l in path.read_text().splitlines() if l and not l.startswith('#') for q,b,w,d,z in [l.split()]}
A=edges(tp);B=edges(root/'NF_AxCount_194/candidate.tm')
diff={str(r):[v,A.get(r)] for r,v in B.items() if r[0].startswith(('k:','k16share')) and A.get(r)!=v}
names,ids,T=p.load_table(tp);cases,_=p.make_cases(sites,ids,T)
cb=[(z[1][1]-(z[1][2].bit_length()-1)) for z in cases if z[1][0]==ids['k:6']]
stats={'cb_scanner_start_offsets':sorted(set(cb)),'max_successor_target_width':0,'min_carry_trailing_zeroes':999,'shifted':[],'oddhalt':[],'min_gap':55}
for i,(path,op,arg) in enumerate(sites):
    if op in ('CI','CD'):
        assert 0<=arg<9
        if op=='CD' and path.endswith('1'):stats['oddhalt'].append([i,path,arg])
        for zero in (False,True):
            if zero and (op=='CI' or path.endswith('1')):continue
            base=p.cut(path,'0',1) if zero else path
            delta,nxt=p.advance(base);pre=nxt
            while nxt not in P:nxt+='0'
            if delta:stats['shifted'].append([i,op,zero,nxt])
            target='0'*(8+delta)+'1'+nxt;marker=target.rfind('1');w=9+len(path)+(1 if zero else 2)
            stats['max_successor_target_width']=max(len(target),stats['max_successor_target_width'])
            stats['min_carry_trailing_zeroes']=min(w-marker-1,stats['min_carry_trailing_zeroes'])
assert stats['max_successor_target_width']<=52 and stats['min_carry_trailing_zeroes']>0
print(json.dumps({'kernel_exceptions':diff,'geometry':stats,'maxdepth':max(map(len,P))},indent=2))
import runpy
graph=runpy.run_path(str(root/'NF_AxCount_194/verify.py'))['register_program'](sites)
cold=[118];reached=set(cold)
for i in cold:
    cmd,arg,successors=graph[i]
    if (cmd,arg)==('CI',0):continue
    for j in successors:
        if j not in reached:reached.add(j);cold.append(j)
assert all(graph[i][:2]!=('CD',0) for i in reached)
print('cold-reachable',len(reached),'prefix',sorted(reached&set(range(10))))
