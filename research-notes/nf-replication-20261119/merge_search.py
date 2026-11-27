"""Bounded simultaneous incoming-edge merges, checked on NF192 local phases."""
import ctypes as c,hashlib,json,time
from pathlib import Path
import phase_search as p

root=Path(__file__).resolve().parent
names,ids,original=p.load_table(root/'NF_AxCount_194/reference/NF192.tm')
sites=json.loads((root/'nf187-source/nf192.sites.json').read_bytes())
cases,counts=p.make_cases(sites,ids,original)
arr=(p.Scenario*len(cases))(*[p.Scenario(p.Config(*a),p.Config(*b),lo,hi) for a,b,lo,hi in cases])
dll=c.CDLL(str(root/'phase_kernel.dll'));dll.phases_check.argtypes=[c.POINTER(c.c_int),c.c_int,c.POINTER(p.Scenario),c.c_int,c.c_int]
dll.phases_check.restype=c.c_int
n=len(original)//2;table=(c.c_int*len(original))(*original)
assert dll.phases_check(table,n,arr,len(cases),512)==-1
started=time.perf_counter();tried=0;wins=[]
for goal in range(n):
    if names[goal].startswith('k') or names[goal]=='d:0':continue
    incoming=[r for r,a in enumerate(original) if a//4==goal and r//2!=goal]
    if not incoming or any(names[r//2].startswith('k') for r in incoming):continue
    for donor in range(n):
        if donor==goal:continue
        for r in incoming:table[r]=4*donor+(original[r]%4)
        tried+=1
        if dll.phases_check(table,n,arr,len(cases),512)==-1:
            live=p.reachable(table,ids['k:64']);cost=len(live)
            if cost<n:
                path=root/f'nf-merge-{goal}-{donor}-{cost}.tm'
                text='#! start k:64\n'+''.join(f'{names[q]} {b} {(table[2*q+b]>>1)&1} {"R" if table[2*q+b]&1 else "L"} {names[table[2*q+b]//4]}\n' for q in sorted(live) for b in (0,1))
                path.write_text(text,newline='\n')
                wins.append({'goal':names[goal],'donor':names[donor],'states':cost,'path':path.name,'sha256':hashlib.sha256(path.read_bytes()).hexdigest()})
        for r in incoming:table[r]=original[r]
result={'candidate_merges_checked':tried,'phase_cases':len(cases),'candidates':wins,'elapsed_seconds':time.perf_counter()-started,'scope':'finite phases only; no candidate accepted without blank, full frames and general simulation'}
(root/'nf192-merge-search.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
