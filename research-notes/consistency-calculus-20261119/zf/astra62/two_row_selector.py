"""Try paired branch edits using the cold-only lookahead after row (99,1)."""
from pathlib import Path
from collections import Counter
import json,time
root=Path(__file__).resolve().parent
env={'__file__':str(root/'engine_rejoin.py')};exec((root/'engine_rejoin.py').read_text(encoding='utf-8-sig').split('passed=0;trials=0;changed=[]')[0],env)
for key in ['base','warm','cold','tails','ENTRY']:globals()[key]=env[key]
region=env['ns']['region']
origin=(99,1)
def one(k,ctx,edit):
    h,bs,n,*_=ctx
    targets=tails(k,h,bs,n)
    q,b=k
    for _ in range(22):
        if not 0<=h<n or q==206:return False
        b=(bs>>h)&1;w,d,q=edit.get((q,b),base[q,b])
        if w!=b:bs^=1<<h
        h+=d
        if (q,h,bs) in targets:return True
    return False
def boot(edit):
    saved=env['ns']['base']
    copy={**saved,**edit}
    env['ns']['check_boot'].__globals__['base']=copy
    try:return env['ns']['check_boot'](origin,edit[origin])
    finally:env['ns']['check_boot'].__globals__['base']=saved
work=0;passed=0;altered=[];time0=time.monotonic()
for x in sorted(region):
    helper=(x,0)
    if helper==origin or helper not in warm:continue
    for a in [0,1]:
        orig_action=(a,1,x)
        for w in [0,1]:
            for d in [-1,1]:
                for q in range(207):
                    act=w,d,q
                    if act==base[helper]:continue
                    edit={origin:orig_action,helper:act}
                    work+=1
                    if not all(one(origin,ctx,edit) for ctx in warm[origin]):continue
                    if not all(one(helper,ctx,edit) for ctx in warm[helper]):continue
                    passed+=1
                    if all(one(k,ctx,edit) for k in edit for ctx in cold.get(k,())):continue
                    rec=boot(edit)
                    altered.append(dict(origin=orig_action,helper=helper,action=act,result=rec))
res=dict(trials=work,warm_rejoins=passed,cold_changes=altered,seconds=time.monotonic()-time0)
(root/'two-row-selector.json').write_text(json.dumps(res,indent=2))
print(work,passed,len(altered),Counter(v['result'][0] for v in altered))

