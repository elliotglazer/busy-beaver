"""Fresh bounded blank trace for the binary-formula candidate, no old trace reuse."""
from pathlib import Path
import hashlib
import json
import sys
sys.path.insert(0,'C:\\Users\\glaze\\Documents\\Codex\\2026-11-12\\k215-optimization\\lanes\\q-machine')
import binary_formula_n as b

HERE=Path(__file__).resolve().parent
source=Path('C:\\Users\\glaze\\Documents\\Codex\\2026-11-12\\k215-optimization\\lanes\\integration\\q195\\q-binary-unguarded.sites.json')
table_path=Path('C:\\Users\\glaze\\Documents\\Codex\\2026-11-12\\k215-optimization\\lanes\\formula-encoding\\q195\\unguarded-normalized122\\candidate.native.tm')
rows=json.loads(source.read_text())
pathmap={row[0]:i for i,row in enumerate(rows)}
physical=[6,2,0,4,3,7,8,5,1]


def frame(tape,head):
    relative={i-head for i in tape}
    path=''
    site=None
    for i in range(64):
        path+=str(int(i in relative))
        if path in pathmap:site=pathmap[path];break
    if site is None:return None
    k=len(path)
    limit=max(relative,default=0)
    while k not in relative and k<=limit+1:k+=1
    marker=k
    values=[]
    k+=1
    while k<=limit:
        if k in relative:return None
        k+=1
        value=0
        while k in relative:value+=1;k+=1
        if value==0:return None
        values.append(value-1)
    if len(values)<9:return None
    return {'site':site,'path':path,'op':rows[site][1:],
            'left':sorted(i for i in relative if i<0),'gap_marker':marker,
            'physical_file':values,'logical_registers':[values[i] for i in physical],
            'relative_ones':sorted(relative)}


def main():
    raw=table_path.read_bytes()
    assert raw.startswith(b'#! start 74\n')
    table=b.q.pa.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n',1))
    state,head,tape=74,0,set()
    used=set()
    valid_sites=set()
    first_ax=None
    for step in range(500000):
        assert state!=254,('Unexpected halt',step)
        if state==84:
            f=frame(tape,head)
            if f is not None and f['left']==[-1]:
                valid_sites.add(f['site'])
                if 50<=f['site']<b.mapped(3693)-28:
                    if first_ax is None:first_ax={'step':step,'site':f['site']}
                    if f['site']==50:
                        assert f['logical_registers']==[4,0,0,0,0,0,0,0,0],f
                        assert f['gap_marker']>=64,f
                        assert all(x==1 for x in f['physical_file'][9:]),f
                        break
        key=state,int(head in tape)
        used.add(key)
        value,direction,state=table[key]
        if value:tape.add(head)
        else:tape.discard(head)
        head+=direction
    else:raise AssertionError('No correct first AX frame within500000 steps')
    assert first_ax=={'step':step,'site':50},first_ax
    report={'status':'PASS_FRESH_BINARY_BLANK_STARTUP',
            'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
            'table_sha256':hashlib.sha256(raw).hexdigest(),
            'steps':step,'native_start':74,'native_root':84,'head':head,
            'final_frame':f,'used_rows':sorted(used),
            'source_sites_before_and_at_entry':sorted(valid_sites),
            'no_prior_AX_execution':True,'bound':500000,
            'scope':'Exact trace of current binary table with full source-frame parse; no old prefix assumed.'}
    out=Path('C:\\Users\\glaze\\Documents\\Codex\\2026-11-12\\k215-optimization\\lanes\\formula-encoding\\q195\\unguarded-normalized122\\startup.json')
    out.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:report[k] for k in ('status','steps','head','source_sha256','table_sha256')}))
    print(json.dumps({'gap':f['gap_marker'],'registers':f['logical_registers'],
                      'physical_fields':len(f['physical_file']),'used_rows':len(used)}))


if __name__=='__main__':main()
