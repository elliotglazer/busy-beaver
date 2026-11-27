"""Compile and price destructive MP consequent transfer on no-zero-push207.

First search only 207 existing target states for the new three-instruction
loop. All four complete symbolic primitive/branch contracts must pass.
The fallback adds the literal decoder pair CD4 / (CI1,CC2), measuring208.
No calculus equivalence is inferred by this structural search.
"""
from pathlib import Path
from types import SimpleNamespace
import json,sys,time,hashlib
R=Path(__file__).resolve().parent
sys.path.insert(0,r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization/lanes/emitter-sharing')
import source_language as s
ns={'__file__':str(R/'full_runtime_baseline.py')}
exec(compile((R/'full_runtime_baseline.py').read_text().split('start=time.monotonic();fail=[]')[0],'setup','exec'),ns)
base=dict(ns['base']);base[114,1]=(1,1,99)
oldnative=ns['native'];native=lambda q:oldnative(q)if q<=209 else q+1000
rt=ns['rt'];physical=ns['physical'];ENTRY=ns['ENTRY'];HALT=ns['HALT']
BIT,RUN,BOX,NONE,step,norm,normL=[rt[x]for x in('BIT','RUN','BOX','NONE','step','norm','normL')]
old=json.loads((R/'mp-no-zero-push207.sites.json').read_text())
tree=s.tree(old);newnode=(('CD',4),(('CI',1),('CC',2)))
assert s.boundary(newnode)==(0,0,False)
new=s.replace(tree,'101010111',newnode);rows=s.sites(new)
graph=s.graph_intervals(rows);assert graph==s.graph_arithmetic(rows)[0]
indices=[i for i,r in enumerate(rows)if r[0].startswith('101010111')]
assert len(indices)==3
def check(T):
    rt['b']=SimpleNamespace(T={(native(q),b):(w,d,native(t))for(q,b),(w,d,t)in T.items()})
    checked=0
    for i in indices:
        path,op,arg=rows[i]
        for zero in([True,False]if op=='CD'else[None]):
            branch=(physical[arg],zero)if zero is not None else None
            eff=('inc',physical[arg])if op=='CI'else('dec',physical[arg])if op=='CD'and zero is False else('none',)
            extra=int(op=='CD'and zero is False)
            dest=graph[i][1][0 if zero is not False else 1]
            target=norm(tuple(BIT(int(x))for x in rows[dest][0])+(RUN(0,1,48+extra-len(rows[dest][0])),BIT(1),BOX(('plain',eff))))
            state=(ENTRY,False,(BIT(1),),tuple(BIT(int(x))for x in path)+(RUN(0,1,48-len(path)),BIT(1),BOX(NONE)));moved=False
            try:
                for tick in range(1000):
                    if moved and state[:2]==(ENTRY,False)and normL(state[2])==normL((BIT(1),))and norm(state[3])==target:break
                    state,m=step(state,branch,[]);moved|=m
                else:raise ValueError('fuel')
                checked+=1
            except Exception as e:return {'pass':False,'cases':checked,'failed_site':i,'branch':zero,'error':repr(e)}
    return {'pass':True,'cases':checked}
def emit(T,name):
    seen=set();todo=[0]
    while todo:
        q=todo.pop()
        if q==209 or q in seen:continue
        seen.add(q);todo.extend(T[q,b][2]for b in(0,1))
    states=sorted(seen);names={q:i for i,q in enumerate(states)};names[209]=len(states)
    tp=R/(name+'.tm');sp=R/(name+'.sites.json')
    tp.write_text(''.join(f'{names[q]} {b} {w} {"R"if d==1 else"L"} {names[t]}\n'for(q,b),(w,d,t)in sorted(T.items())if q in seen))
    sp.write_bytes(s.compact(rows))
    receipt={'status':'UNACCEPTED_DESTRUCTIVE_MP_CANDIDATE','working_states':len(states),'native_to_dense':names,'table_sha256':hashlib.sha256(tp.read_bytes()).hexdigest(),'source_sha256':hashlib.sha256(sp.read_bytes()).hexdigest(),'source_metrics':s.metrics(new),'semantic_effect':'Successful MP returns consequent in T and clears D. Failed MP, AX and Shift unchanged.','local_loop_contract':check(T),'full_runtime':'pending','blank_startup':'pending'}
    (R/(name+'-receipt.json')).write_text(json.dumps(receipt,indent=2)+'\n')
    return {k:v for k,v in receipt.items()if k!='native_to_dense'}
started=time.monotonic();records=[];survivors=[]
for q in sorted({q for q,b in base}):
    T=dict(base);T[114,1]=(1,1,q)
    result=check(T);records.append({'entry':q,**result})
    if result['pass']:survivors.append({'entry':q,**emit(T,'mp-transfer207-'+str(q))})
T=dict(base);T[210,0]=(0,1,112);T[210,1]=(1,1,53);T[114,1]=(1,1,210)
fresh=emit(T,'mp-transfer208')
report={'existing_states_tested':len(records),'seconds':time.monotonic()-started,'survivors':survivors,'fallback':fresh,'records':records}
(R/'destructive-mp-transfer-intake.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k!='records'}))
