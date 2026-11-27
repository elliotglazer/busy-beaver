"""Fresh exact blank-tape startup for the full-first-order Q candidate."""
from pathlib import Path
import hashlib
import json
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'formula-encoding/pa196-backend'))
import baseline as pa

source=HERE/'q219-bundle-TEM.sites.json'
table_path=HERE/'allocation-q219-bundle-first-TEM/candidate.native.tm'
rows=json.loads(source.read_text())
pathmap={r[0]:i for i,r in enumerate(rows)}
physical=[6,2,0,4,3,7,8,5,1]
ax_end=3693+len(rows)-3812

def frame(tape,head):
    relative={i-head for i in tape}
    path='';site=None
    for i in range(64):
        path+=str(int(i in relative))
        if path in pathmap:site=pathmap[path];break
    if site is None:return None
    k=len(path);limit=max(relative,default=0)
    while k not in relative and k<=limit+1:k+=1
    marker=k;values=[];k+=1
    while k<=limit:
        if k in relative:return None
        k+=1;value=0
        while k in relative:value+=1;k+=1
        if value==0:return None
        values.append(value-1)
    if len(values)<9:return None
    return {'site':site,'path':path,'op':rows[site][1:],
      'left':sorted(i for i in relative if i<0),'gap_marker':marker,
      'physical_file':values,'logical_registers':[values[i]for i in physical],
      'relative_ones':sorted(relative)}

def main():
    raw=table_path.read_bytes();assert raw.startswith(b'#! start 74\n')
    table=pa.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n',1))
    state,head,tape=74,0,set();used=set();sites=set();first_ax=None
    for step in range(500000):
        assert state!=254,('Unexpected halt',step)
        if state==84:
            f=frame(tape,head)
            if f is not None and f['left']==[-1]:
                sites.add(f['site'])
                if 50<=f['site']<ax_end:
                    if first_ax is None:first_ax={'step':step,'site':f['site']}
                    if f['site']==50:
                        assert f['logical_registers']==[4,0,0,0,0,0,0,0,0],f
                        assert f['gap_marker']>=64,f
                        assert all(x==1 for x in f['physical_file'][9:]),f
                        break
        key=state,int(head in tape);used.add(key)
        value,direction,state=table[key]
        if value:tape.add(head)
        else:tape.discard(head)
        head+=direction
    else:raise AssertionError('No correct first AX frame within500000steps')
    assert first_ax=={'step':step,'site':50},first_ax
    report={'status':'PASS_FRESH_FULL_Q_STARTUP','source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
      'table_sha256':hashlib.sha256(raw).hexdigest(),'steps':step,'head':head,
      'native_start':74,'native_root':84,'final_frame':f,'used_rows':sorted(used),
      'source_sites_before_and_at_entry':sorted(sites),'no_prior_AX_execution':True,
      'bound':500000,'scope':'Exact current-table blank trace and complete source frame, not a kernel certificate.'}
    (HERE/'allocation-q219-bundle-first-TEM/startup.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:report[k]for k in ('status','steps','head','source_sha256','table_sha256')}))
    print(json.dumps({'gap':f['gap_marker'],'registers':f['logical_registers'],'physical_fields':len(f['physical_file'])}))

if __name__=='__main__':main()
