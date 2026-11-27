"""Small explicit blank initializer for a PA-engine source candidate.
Writes the entire canonical tape, then enters native decoder root84. Does not
reuse the old machine's blank initialization. No proof-search correctness claim.
"""
from pathlib import Path
import argparse,hashlib,json

PHYSICAL=[6,2,0,4,3,7,8,5,1]

def read_table(path):
    table={}
    for line in path.read_text().splitlines():
        if not line or line.startswith('#'):continue
        q,b,w,d,n=line.split()
        q,b,w,n=map(int,(q,b,w,n));assert b in(0,1) and w in(0,1) and d in('L','R')
        assert(q,b)not in table;table[q,b]=(w,1 if d=='R'else -1,n)
    return table


def initialize(table,root=84,halt=254,gap=48,next_candidate=2,spares=1):
    assert spares>=1 and gap>=2
    original=dict(table);working={q for q,_ in table}
    assert root in working and halt not in working
    assert set(table)=={(q,b)for q in working for b in(0,1)}
    assert all(t in working or t==halt for w,d,t in table.values())
    logical=[next_candidate]+[0]*8
    physical=[0]*9
    for i,j in enumerate(PHYSICAL):physical[j]=logical[i]
    physical += [1]*spares
    filebits=[]
    for val in physical:filebits += [0]+[1]*(val+1)
    # Beginning at cell -1: marker; gap zeros; header; complete unary file.
    bits=[1]+[0]*gap+[1]+filebits
    fresh=max(working)+1
    labels=[]
    while len(labels)<len(bits)+4:
        if fresh!=halt:labels.append(fresh)
        fresh+=1
    start=labels[0];writes=labels[1:len(bits)+1];scan,peek,padding=labels[-3:]
    assert len(set([start,*writes,scan,peek,padding]))==len(bits)+4
    out=dict(table)
    for b in(0,1):out[start,b]=(0,-1,writes[0])
    for i,(q,bit)in enumerate(zip(writes,bits)):
        action=(bit,1,writes[i+1])if i+1<len(writes)else(bit,-1,scan)
        for b in(0,1):out[q,b]=action
    out[scan,1]=(1,-1,scan);out[scan,0]=(0,-1,peek)
    out[peek,1]=(1,-1,scan);out[peek,0]=(0,-1,padding)
    out[padding,0]=(0,-1,padding);out[padding,1]=(1,1,root)
    desired={i-1 for i,bit in enumerate(bits)if bit}
    tape=set();head=0;q=start
    for ticks in range(10000):
        if q==root:break
        w,d,q=out[q,int(head in tape)]
        if w:tape.add(head)
        else:tape.discard(head)
        head+=d
    else:raise AssertionError('initializer did not finish')
    assert head==0 and tape==desired
    assert all(out[k]==v for k,v in original.items())
    # Remove only syntactically unreachable states in the newly emitted table.
    reach={start};todo=[start]
    while todo:
        cur=todo.pop()
        for b in(0,1):
            target=out[cur,b][2]
            if target!=halt and target not in reach:reach.add(target);todo.append(target)
    kept={(q,b):out[q,b]for q in reach for b in(0,1)}
    labels=[start]+sorted(reach-{start});dense={q:i for i,q in enumerate(labels)};dense[halt]=len(labels)
    native=(f'#! start {start}\n'+''.join(f'{q} {b} {w} {"R"if d==1 else"L"} {t}\n'
           for(q,b),(w,d,t)in sorted(kept.items()))).encode()
    binary=''.join(f'{dense[q]} {b} {w} {"R"if d==1 else"L"} {dense[t]}\n'
           for q in labels for b in(0,1)for w,d,t in[kept[q,b]]).encode()
    report={'status':'PASS_EXACT_BLANK_INITIALIZER','native_start':start,'native_root':root,
            'native_halt':halt,'dense_start':0,'dense_halt':len(labels),'states':len(labels),
            'input_states':len(working),'initializer_states_added':len(bits)+4,
            'unreachable_states_omitted':len(out)//2-len(kept)//2,'initialization_steps':ticks,
            'head':head,'one_cells':sorted(tape),'logical_registers':logical,
            'physical_file':physical,'gap':gap,'input_rows_unchanged':True,
            'native_sha256':hashlib.sha256(native).hexdigest(),'dense_sha256':hashlib.sha256(binary).hexdigest(),
            'scope':'Exact finite blank-to-canonical-root trace. All-natural runtime and PRA calibration remain separate obligations.'}
    return native,binary,report


if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--input',type=Path);ap.add_argument('--output',type=Path)
    ap.add_argument('--self-test',action='store_true');ap.add_argument('--gap',type=int,default=48);args=ap.parse_args()
    if args.self_test:
        _,_,report=initialize({(84,b):(b,1,254)for b in(0,1)})
        print(json.dumps(report,indent=2))
    else:
        assert args.input and args.output
        assert not args.output.exists();args.output.mkdir(parents=True)
        native,binary,report=initialize(read_table(args.input),gap=args.gap)
        report['input_path']=str(args.input);report['input_sha256']=hashlib.sha256(args.input.read_bytes()).hexdigest()
        (args.output/'machine.native.tm').write_bytes(native)
        (args.output/'machine.tm').write_bytes(binary)
        (args.output/'initializer.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
        print(json.dumps({k:v for k,v in report.items()if k not in('one_cells',)},indent=2))
