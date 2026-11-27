"""Generate NF192 phase cases and perform bounded, scenario-preserving edits.

Finite phases do not by themselves certify blank startup or unbounded
simulation. Every smaller graph is saved as an unaccepted candidate.
"""
from pathlib import Path
import ctypes as c,hashlib,json,random,time,argparse,os

ROOT=Path(__file__).resolve().parent
class Config(c.Structure):
    _fields_=[('q',c.c_int),('h',c.c_int),('bits',c.c_ulonglong)]
class Scenario(c.Structure):
    _fields_=[('begin',Config),('end',Config),('left',c.c_int),('right',c.c_int)]

def load_table(path):
    rows=[x.split() for x in path.read_text().splitlines() if x and not x.startswith('#')]
    names=sorted({x[0] for x in rows})+['halt'];ids={q:i for i,q in enumerate(names)}
    table=[-1]*(2*(len(names)-1))
    for q,b,w,d,t in rows:
        ix=2*ids[q]+int(b);assert table[ix]==-1
        table[ix]=4*ids[t]+2*int(w)+(d=='R')
    assert min(table)>=0
    return names,ids,table

def cut(path,bit,n):
    for _ in range(n):
        k=path.rfind(bit);assert k>=0;path=path[:k]
    return path

def advance(path):
    k=path.rfind('0')
    return (0,path[:k]+'1') if k>=0 else (-1,'')

def step(table,config):
    q,h,bits=config
    a=table[2*q+((bits>>h)&1)]
    return a//4,h+(1 if a&1 else -1),(bits|(1<<h)) if a&2 else (bits&~(1<<h))

def python_check(table,case,cap):
    before,after,left,right=case;now=before
    for _ in range(cap):
        q,h,bits=now
        if q>=len(table)//2 or not left<=h<right:return False
        now=step(table,now)
        if now==after:return True
    return False

def make_cases(sites,ids,table):
    offset=16;cases=[];counts={}
    depth=max(len(p) for p,_,_ in sites)
    assert depth+offset+3<64
    def ones(path,delta=0):
        return (1<<(offset+delta-1))|sum((int(b)<<(offset+delta+j)) for j,b in enumerate(path))
    def cfg(q,h,bits):return ids[q],h+offset,bits
    def add(kind,before,after,left,right):
        cases.append((before,after,left+offset,right+offset));counts[kind]=counts.get(kind,0)+1
    selector=['k:22','k:25','k:51','k:32','k:48','k:55','k:60','k:33','k:36']
    for path,op,operand in sites:
        n=len(path);base=ones(path)
        if op in ('CI','CD'):
            for phase in ('00','11','01'):
                bits=ones(path+phase)
                if phase=='00':end=cfg('k:49' if op=='CI' else 'k:24',n+1,bits)
                elif phase=='11':end=cfg(selector[operand],n+1,bits&~(1<<(offset+n)))
                else:end=cfg('k:64' if op=='CI' else 'k:0',n+2,bits&~(1<<(offset+n+1)))
                add('arithmetic',cfg('d:0',0,bits),end,-1,n+2)
            if op=='CD' and path.endswith('00000'):
                bits=ones(path+'01')
                add('shifted',cfg('d:0',n-5,bits),cfg('k:0',n+2,bits&~(1<<(offset+n+1))),-1,n+2)
        elif op=='CC':
            add('continue',cfg('d:0',0,base),cfg('d:0',0,ones(cut(path,'1',operand))),-8,depth+1)
        elif op=='CB':
            delta,endpath=advance(cut(path,'0',operand));want=ones(endpath,delta)
            before=cfg('d:0',0,base);now=before
            for tick in range(512):
                if now[0]==ids['k:6']:break
                assert -2+offset<=now[1]<n+2+offset
                now=step(table,now)
            else:raise AssertionError('break prefix did not finish')
            assert now[2]==want and want.bit_length()-1<now[1]
            add('break_prefix',before,now,-2,n+2)
            add('break_return',(ids['k:2'],want.bit_length()-1,want),cfg('d:0',delta,want),delta-9,depth+1)
        else:raise ValueError(op)
    # The only editable kernel edge implements these two finite donor cases.
    if 'k16share:1' in ids:
        add('kernel_donor',cfg('k16share:1',1,0),cfg('k16share:1',0,0),-1,3)
        add('kernel_donor',cfg('k16share:1',1,1<<offset),cfg('k:2',0,1<<offset),-1,3)
    return cases,counts

def reachable(table,start):
    seen={start};todo=[start];n=len(table)//2
    for q in todo:
        for b in (0,1):
            z=table[2*q+b]//4
            if z<n and z not in seen:seen.add(z);todo.append(z)
    return seen

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--rounds',type=int,default=0);ap.add_argument('--seed',type=int,default=187)
    ap.add_argument('--table',default='NF_AxCount_194/reference/NF192.tm')
    ap.add_argument('--sites',default='nf187-source/nf192.sites.json')
    ap.add_argument('--prefix',default='nf192');ap.add_argument('--target',type=int,default=187)
    args=ap.parse_args();assert 0<=args.rounds<=20000
    assert args.prefix.replace('-','').replace('_','').isalnum()
    names,ids,original=load_table(ROOT/args.table)
    sites=json.loads((ROOT/args.sites).read_bytes())
    cases,counts=make_cases(sites,ids,original);cap=512;n=len(original)//2
    arr=(Scenario*len(cases))(*[Scenario(Config(*a),Config(*b),lo,hi) for a,b,lo,hi in cases])
    dll=c.CDLL(str(ROOT.parent/'phase_kernel.dll'))
    ints=c.POINTER(c.c_int)
    dll.phases_check.argtypes=[ints,c.c_int,c.POINTER(Scenario),c.c_int,c.c_int];dll.phases_check.restype=c.c_int
    dll.phases_neighbors.argtypes=[ints,c.c_int,c.POINTER(Scenario),c.c_int,c.c_int,c.c_int,ints,c.POINTER(Config),ints]
    dll.phases_neighbors.restype=c.c_int
    table=(c.c_int*len(original))(*original)
    assert all(python_check(original,x,cap) for x in cases)
    assert dll.phases_check(table,n,arr,len(cases),cap)==-1
    rng=random.Random(args.seed)
    # Cross-check the C result against a separate Python simulator on corruptions.
    for _ in range(32):
        row=rng.randrange(2*n);old=table[row];table[row]=rng.randrange(4*n)
        want=next((i for i,s in enumerate(cases) if not python_check(table,s,cap)),-1)
        assert dll.phases_check(table,n,arr,len(cases),cap)==want
        table[row]=old
    out=(c.c_int*(4*n))();prefix=(Config*len(cases))();caseids=(c.c_int*len(cases))()
    editable=[2*q+b for q,name in enumerate(names[:-1]) for b in (0,1) if not name.startswith('k')]
    if 'k16share:1' in ids:editable.append(2*ids['k16share:1'])
    visited={tuple(table)};bank=[tuple(table)];best=n;events=[];start=time.perf_counter()
    goal=-1;age=0;stuck=0;last_indeg=999;targeted=0;trials=0
    for roundno in range(args.rounds):
        if goal<0 or age>=28 or stuck>8:
            table[:]=rng.choice(bank);goal=-1;age=0;stuck=0
        live=reachable(table,ids['k:64'])
        indeg={q:0 for q in live}
        for q in live:
            for b in (0,1):
                z=table[2*q+b]//4
                if z in live and z!=q:indeg[z]+=1
        goals=[q for q in live if 0<indeg[q]<=4 and not names[q].startswith('k')]
        if not goals:break
        if goal<0 or goal not in goals:
            goal=rng.choice(goals);last_indeg=indeg[goal]
        incoming=[r for r in editable if r//2 in live and r//2!=goal and table[r]//4==goal]
        near={goal}
        for r in incoming:near.update((r//2,table[r^1]//4))
        near.update(table[2*goal+b]//4 for b in (0,1))
        others=[r for r in editable if r not in incoming and r//2!=goal and r//2 in live]
        rng.shuffle(others);rng.shuffle(incoming)
        if rng.randrange(5):others.sort(key=lambda r: not (r//2 in near or table[r]//4 in near))
        rows=incoming+others
        changed=False
        for row in rows:
            k=dll.phases_neighbors(table,n,arr,len(cases),cap,row,out,prefix,caseids)
            trials+=4*n
            assert k>=0
            opts=list(out[:k]);rng.shuffle(opts);old=table[row]
            for action in opts:
                if action//4==goal:continue
                table[row]=action;key=tuple(table)
                if key not in visited and len(reachable(table,ids['k:64']))<=best:
                    assert dll.phases_check(table,n,arr,len(cases),cap)==-1
                    visited.add(key);changed=True;targeted+=int(row in incoming);break
                table[row]=old
            if changed:break
        cost=len(reachable(table,ids['k:64']))
        if cost<best:
            best=cost;live=reachable(table,ids['k:64'])
            bank=[tuple(table)];goal=-1
            target=ROOT/f'{args.prefix}-{cost}-candidate-seed{args.seed}.tm'
            text='#! start k:64\n'+''.join(f'{names[q]} {b} {(table[2*q+b]>>1)&1} {"R" if table[2*q+b]&1 else "L"} {names[table[2*q+b]//4]}\n' for q in sorted(live) for b in (0,1))
            target.write_text(text,encoding='utf-8',newline='\n')
            events.append({'round':roundno,'states':cost,'path':target.name,'sha256':hashlib.sha256(target.read_bytes()).hexdigest()})
        elif changed:
            cur=sum(table[r]//4==goal and r//2!=goal for r in editable if r//2 in live)
            if cur<last_indeg:stuck=0;last_indeg=cur
            else:stuck+=1
            age+=1
            if rng.randrange(7)==0 or age==1:
                if len(bank)<160:bank.append(tuple(table))
                else:bank[rng.randrange(1,len(bank))]=tuple(table)
        else:stuck+=1
        if roundno%250==0:print(json.dumps({'round':roundno,'states':cost,'unique_tables':len(visited),'trials':trials,'targeted':targeted}),flush=True)
        if best<=args.target:break
    report={'baseline_states':n,'baseline_table_sha256':hashlib.sha256((ROOT/args.table).read_bytes()).hexdigest(),
            'source_path':args.sites,'source_sha256':hashlib.sha256((ROOT/args.sites).read_bytes()).hexdigest(),
            'source_rows':len(sites),'phase_cases':len(cases),'counts':counts,'native_python_corruption_comparisons':32,
            'seed':args.seed,'rounds_requested':args.rounds,'best_candidate_states':best,'events':events,'trials':trials,'targeted':targeted,'unique_tables':len(visited),
            'elapsed_search_seconds':time.perf_counter()-start,'scope':'finite local phases only; all smaller tables remain unaccepted pending blank startup, full frames, and an unbounded correctness argument'}
    (ROOT/f'{args.prefix}-phase-search-{args.seed}-{args.rounds}.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)

if __name__=='__main__':main()

