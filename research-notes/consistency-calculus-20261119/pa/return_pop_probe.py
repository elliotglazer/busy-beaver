"""Retarget PA return to guard-zero+pop; full symbolic primitive check."""
from pathlib import Path
from types import SimpleNamespace
import sys,json,time,hashlib
ROOT=Path(__file__).resolve().parent
BACK=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/formula-encoding/pa196-backend')
sys.path.insert(0,str(BACK))
import baseline as e
rtpath=BACK/'runtime_footprint.py'
code=rtpath.read_text().split('def decode_prefix')[0].replace('import baseline as b','')

def verify(T,rows,only=None):
    rt={'b':SimpleNamespace(T=T)};exec(compile(code,str(rtpath),'exec'),rt)
    BIT,RUN,BOX,NONE,step,norm,normL=[rt[x]for x in('BIT','RUN','BOX','NONE','step','norm','normL')]
    cfg=e.s.graph_intervals(rows);checked=0;maxsteps=0;fail=[]
    for i,(p,op,arg) in enumerate(rows):
        if only is not None and i not in only:continue
        for br in ([True,False]if op=='CD'else[None]):
            branch=(rt['physical'][arg],br)if br is not None else None
            eff=('inc',rt['physical'][arg])if op=='CI'else('dec',rt['physical'][arg])if op=='CD'and br is False else('none',)
            dest=None if op=='CH'else rows[cfg[i][1][0 if br is not False else 1]][0]
            targets=[]if dest is None else [norm(tuple(BIT(int(x))for x in dest)+(RUN(0,1,48+extra-len(dest)),BIT(1),BOX(('plain',eff))))for extra in range(4)]
            state=(84,False,(BIT(1),),tuple(BIT(int(x))for x in p)+(RUN(0,1,48-len(p)),BIT(1),BOX(NONE)));moved=False
            try:
                for tick in range(2500):
                    if moved and op=='CH'and state[0]==254:break
                    if moved and state[:2]==(84,False)and normL(state[2])==normL((BIT(1),))and norm(state[3])in targets:break
                    state,m=step(state,branch,[]);moved|=m
                else:raise ValueError('fuel')
                checked+=1;maxsteps=max(maxsteps,tick)
            except Exception as ex:
                fail.append({'site':i,'path':p,'op':op,'arg':arg,'branch':br,'error':repr(ex)});return {'status':'FAIL','cases':checked,'failures':fail}
    return {'status':'PASS','cases':checked,'max_steps':maxsteps,'failures':fail}

def main():
    rows=[list(r)for r in e.rows];assert rows[3799]==['101011','CC',3];rows[3799][1:]=['CB',1]
    records=[]
    for target in(10,40,302):
        T=dict(e.T);T[18,1]=(0,-1,target)
        r={'target':target,'single':verify(T,rows,{3799})};records.append(r);print(json.dumps(r),flush=True)
        if r['single']['status']!='PASS':continue
        r['full']=verify(T,rows);print(json.dumps(r['full']),flush=True)
        name=f'return-pop-{target}';raw=e.s.compact(rows);(ROOT/(name+'.sites.json')).write_bytes(raw)
        tab=''.join(f'{q} {b} {w} {"R" if d==1 else "L"} {z}\n'for q,b in sorted(T)for w,d,z in[T[q,b]])
        (ROOT/(name+'.native.tm')).write_bytes(tab.encode());r.update(file=name,states=len(T)//2,source_sha256=hashlib.sha256(raw).hexdigest(),table_sha256=hashlib.sha256(tab.encode()).hexdigest())
    (ROOT/'return-pop-probe.json').write_text(json.dumps({'status':'SEMANTIC_CHANGE_PROBE_NOT_ACCEPTED','records':records},indent=2)+'\n')
if __name__=='__main__':main()
