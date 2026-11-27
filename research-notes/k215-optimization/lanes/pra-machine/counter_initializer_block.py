"""Compact exact blank initializer using a five-bit countdown and two-cell extensions.
The 364-state reference and its 271-state runtime are not modified.
"""
from pathlib import Path
import argparse,hashlib,json
from blank_initializer import read_table


def compile_initializer(kernel,bits=5,block=2,root=84,halt=254):
    assert bits>=2
    count=1<<bits;gap=count*block
    file=[0,0,0,0,0,0,2,0,0,1]
    filebits=[]
    for n in file:filebits += [0]+[1]*(n+1)
    code={}
    def row(q,b,w,d,t):
        assert(q,b)not in code;code[q,b]=(w,d,t)
    def both(q,w,d,t):
        for b in(0,1):row(q,b,w,d,t)
    both('start',1,-1,'setup_marker')
    both('setup_marker',1,-1,'setup_sep1')
    both('setup_sep1',0,-1,'setup_sep2')
    both('setup_sep2',0,-1,'counter0')
    for i in range(2*bits):
        both('counter'+str(i),1,-1 if i+1<2*bits else 1,
             'counter'+str(i+1)if i+1<2*bits else 'walk_bit')
    # Counter pairs are 1b, with two zeros on each end. Walk towards its right.
    row('walk_sep',1,1,1,'walk_bit');row('walk_sep',0,0,1,'end_sep')
    for b in(0,1):row('walk_bit',b,b,1,'walk_sep')
    both('end_sep',0,1,'pass_marker');both('pass_marker',1,1,'to_end')
    row('to_end',0,0,1,'to_end');row('to_end',1,0,1,'extend')
    for i in range(block):
        name='extend'if i==0 else 'extend'+str(i)
        both(name,1 if i+1==block else 0,-1 if i+1==block else 1,'back_gap'if i+1==block else 'extend'+str(i+1))
    row('back_gap',0,0,-1,'back_gap');row('back_gap',1,1,-1,'skip_sep1')
    both('skip_sep1',0,-1,'skip_sep2');both('skip_sep2',0,-1,'decrement')
    row('decrement',1,0,1,'walk_sep');row('decrement',0,1,-1,'borrow_sep')
    row('borrow_sep',1,1,-1,'decrement');row('borrow_sep',0,0,1,'erase_counter')
    # On underflow every counter bit is1; erase that contiguous block.
    row('erase_counter',1,0,1,'erase_counter');row('erase_counter',0,0,1,'erase_sep2')
    both('erase_sep2',0,1,'final_marker');both('final_marker',1,1,'to_header')
    row('to_header',0,0,1,'to_header');row('to_header',1,1,1,'file0')
    for i,bit in enumerate(filebits):
        both('file'+str(i),bit,1 if i+1<len(filebits)else -1,
             'file'+str(i+1)if i+1<len(filebits)else 'return_scan')
    row('return_scan',1,1,-1,'return_scan');row('return_scan',0,0,-1,'return_peek')
    row('return_peek',1,1,-1,'return_scan');row('return_peek',0,0,-1,'return_padding')
    row('return_padding',0,0,-1,'return_padding');row('return_padding',1,1,1,root)
    names=list(dict.fromkeys(q for q,b in code));fresh=max(q for q,b in kernel)+1;ids={}
    for name in names:
        while fresh==halt:fresh+=1
        ids[name]=fresh;fresh+=1
    table=dict(kernel)
    for(q,b),(w,d,t)in code.items():table[ids[q],b]=(w,d,ids[t]if isinstance(t,str)else t)
    desired={-1,gap}|{gap+1+i for i,b in enumerate(filebits)if b}
    q=ids['start'];head=0;tape=set();extensions=0;counter_checks=0;last=None
    for tick in range(100000):
        if q==root:break
        if q==ids['extend']:extensions+=1
        if q==ids['decrement']and head==-4:
            # Immediately after each extension, the counter has its previous value.
            value=sum((1<<i)for i in range(bits)if -4-2*i in tape)
            assert value==(count-extensions)%count
            counter_checks+=1
        last=(q,int(head in tape));w,d,q=table[last]
        if w:tape.add(head)
        else:tape.discard(head)
        head+=d
    else:raise AssertionError('counter initializer did not terminate')
    assert extensions==count and counter_checks==count
    assert head==0 and tape==desired
    assert all(table[k]==v for k,v in kernel.items())
    reach={ids['start']};todo=list(reach)
    while todo:
        q=todo.pop()
        for b in(0,1):
            t=table[q,b][2]
            if t!=halt and t not in reach:reach.add(t);todo.append(t)
    table={k:v for k,v in table.items()if k[0]in reach}
    order=[ids['start']]+sorted(reach-{ids['start']});dense={q:i for i,q in enumerate(order)};dense[halt]=len(order)
    native=(f'#! start {ids["start"]}\n'+''.join(f'{q} {b} {w} {"R"if d==1 else"L"} {t}\n'for(q,b),(w,d,t)in sorted(table.items()))).encode()
    binary=''.join(f'{dense[q]} {b} {w} {"R"if d==1 else"L"} {dense[t]}\n'for q in order for b in(0,1)for w,d,t in[table[q,b]]).encode()
    report={'status':'PASS_EXACT_COUNTER_INITIALIZER','states':len(order),'input_states':len(kernel)//2,
            'initializer_states':len(ids),'native_start':ids['start'],'native_root':root,'native_halt':halt,
            'dense_start':0,'dense_root':dense[root],'dense_halt':len(order),'gap':gap,
            'physical_file':file,'logical_registers':[2,0,0,0,0,0,0,0,0],
            'initialization_steps':tick,'counter_bits':bits,'extension_block':block,'extensions':extensions,
            'counter_invariant_checks':counter_checks,'one_cells':sorted(desired),'head':head,
            'input_rows_unchanged':True,'last_initializer_row':last,
            'dense_sha256':hashlib.sha256(binary).hexdigest(),'native_sha256':hashlib.sha256(native).hexdigest(),
            'scope':'Exact complete blank-to-canonical frame and countdown trace. Runtime and PRA calibration checked separately.'}
    return native,binary,report

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--input',type=Path,required=True);ap.add_argument('--output',type=Path,required=True)
    args=ap.parse_args();assert not args.output.exists()
    native,binary,report=compile_initializer(read_table(args.input))
    args.output.mkdir(parents=True)
    report['input_path']=str(args.input);report['input_sha256']=hashlib.sha256(args.input.read_bytes()).hexdigest()
    (args.output/'machine.native.tm').write_bytes(native);(args.output/'machine.tm').write_bytes(binary)
    (args.output/'initializer.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in report.items()if k not in('one_cells',)},indent=2))

