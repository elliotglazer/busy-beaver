"""Bind reviewed adjunction source, complete runtime and exact blank startup."""
from pathlib import Path
import argparse
import hashlib
import json
import adjunction_price as a
import check_q_pa_source as p
from package_q233 import write_once

HERE = Path(__file__).resolve().parent
q = a.q
PINS = {'ps0':'f34aaa827c7039db49ce31f7da255c331db867b8536020eeca8660f887e80d1e',
        'minimal_predicative':'2c27550131cee66ee9066e129a48065d9f9241ec550f136caa947130480d8b53',
        'guarded_n':'18a53543722209f388e729776f009ada7bf16b7022c613a479e84863eafdfd9d',
        'dense_seed_n':'9c57120395491dde9267350a7ca3729ab484afd4b65cd3c04f4f65decc27fe1d',
        'no_right_n':'afda58bc6dc7c47b469acf7ad4bae90ae7ea27b22fbfef91df83abfbbd99c5b8',
        'goal_false_n':'bd4afc90af7cc9f34f50bff29f210068de9cbe57ff546c4d501014cb5b597721',
        'prefix_seed_n':'d314395efe4bad1a6bba13e8de4976f3839522f7c50706c7fafb58d73df7bdc2'}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def encode(f,env):
    if isinstance(f,str):
        return int(f) if f.isdigit() else env[f]
    op,x,y = f
    return p.C(2 if op=='A' else 4,2 if op=='A' else 3 if op=='E' else 0,
               encode(x,env),encode(y,env))


def source_contract(name,source):
    axioms = a.theories[name]+a.common+[('bridge',a.bridge)]
    tokens = [t for _,f in axioms for t in q.old.q.tokens(f)]
    emitter = q.old.q.balance([a.mac[t] for t in tokens])
    unoptimized = q.sp.apply_closed_splices(q.pa.tree,{(503,3658):emitter})
    unoptimized = q.sp.apply_closed_splices(unoptimized,{(50,131):q.mac['2']})
    rows = json.loads(source.read_text())
    assert [r[1:] for r in rows] == [r[1:] for r in q.s.sites(unoptimized)]
    graph = q.s.graph_intervals(rows)
    assert graph == q.s.graph_arithmetic(rows)[0]
    assert graph == q.s.graph_intervals(q.s.sites(unoptimized))

    # Exact unchanged suffix of PA's AX prefix after its replaced dummy.
    top,stack = 2,['old_top']
    regs = {'a':'selector','d':'old_d','h':'old_h'}
    ops = ['readH','push','copyH','push','copyD','cons','readD',
           'push','copyD','cons','push','copyD','push','copyH','cons',
           'push','copyA','push','copyH','cons','cons','cons']
    def push(v):
        nonlocal top
        stack.append(top)
        top=v
    for op in ops:
        if op=='push':push(0)
        elif op.startswith('copy'):top=p.add(top,regs[{'copyA':'a','copyD':'d','copyH':'h'}[op]])
        elif op=='cons':top=p.C(4,0,stack.pop(),top)
        elif op=='readH':regs['h']=p.add(regs['h'],'y')
        elif op=='readD':regs['d']=p.add(regs['d'],'x')
        else:raise AssertionError(op)
    D,H,c,u = regs['d'],regs['h'],regs['a'],'old_d'
    rho = p.C(4,0,p.C(4,0,p.C(4,0,H,u),D),p.C(4,0,p.C(4,0,D,H),p.C(4,0,c,H)))
    assert top==rho and stack==['old_top',2]
    env={'a':D,'b':H,'c':c}
    for token in tokens:
        if token in env:push(env[token])
        elif token.isdigit():push(int(token))
        else:top=p.C(2 if token=='A' else 4,2 if token=='A' else 3 if token=='E' else 0,stack.pop(),top)
    expected=[encode(f,env) for _,f in axioms]
    assert encode(a.F,{})==15 and encode(a.bridge,{})==548
    assert top==548 and stack==['old_top',2,rho]+expected[:-1]
    assert len(expected)==9 and len(stack)-1==10
    return {'status':'PASS_UNIFORM_AXIOM_STACK_COMPOSITION','source_sha256':sha(source),
            'formula_rows':9,'unconditional_stack_heads':10,'prefix_operations':len(ops),
            'same_instruction_word_and_CFG_as_explicit_macros':True,
            'stack':'[A8,...,A1,rho8,2,old_top] ++ old_stack',
            'before_guard_top':548,'after_guard_top':'548 if selector differs from D,H; otherwise0',
            'remaining_register_contract':'Inherited unchanged PA guard clears selector,D,H and preserves stack/scratch.'}


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--theory',choices=tuple(PINS),required=True)
    ap.add_argument('--states',type=int,required=True)
    args=ap.parse_args()
    name,n=args.theory,args.states
    source=HERE/('prefix-seed-n.sites.json' if name=='prefix_seed_n' else 'goal-false-n.sites.json' if name=='goal_false_n' else 'no-right-n.sites.json' if name=='no_right_n' else 'dense-seed-n.sites.json' if name=='dense_seed_n' else 'guarded-n.sites.json' if name=='guarded_n' else f'adjunction-{name}.sites.json')
    assert sha(source)==PINS[name]
    prior=HERE/'q229-summary.json'
    prior_hash=sha(prior)
    assert prior_hash=='8907334a979e293a6f5e4410ba62490436f5ade2261c5165dcaaa6b5d82398f6'
    allocation=HERE/('prefix-seed-n-allocation' if name=='prefix_seed_n' else 'goal-false-n-allocation' if name=='goal_false_n' else 'no-right-n-allocation' if name=='no_right_n' else 'dense-seed-n-allocation' if name=='dense_seed_n' else 'guarded-n-allocation' if name=='guarded_n' else f'adjunction-{name}-allocation')
    native_path=allocation/'candidate.native.tm'
    runtime_path=allocation/'runtime64.json'
    runtime=json.loads(runtime_path.read_text())
    assert runtime['status']=='PASS' and runtime['cases_checked']==runtime['expected_cases']
    assert runtime['frame_gap_constant']==64 and runtime['max_extra']==1
    assert runtime['source_sha256']==sha(source) and runtime['table_sha256']==sha(native_path)
    assert not runtime['native_box_mismatches'] and runtime['states']==n
    if name=='prefix_seed_n':
        import prefix_seed_n
        contract=prefix_seed_n.composition(source)
        assert prefix_seed_n.word_checks()==19
        contract['source_sha256']=sha(source)
        assert sha(HERE/'q200-goal_false_n/machine.tm')=='77c3810d99d924fce0127d8557206aae2eaa155b080d6c2da815c158f7353e9e'
        assert sha(HERE/'goal-false-n.sites.json')==PINS['goal_false_n']
    elif name=='goal_false_n':
        import goal_false_n
        contract=goal_false_n.composition(source)
        assert goal_false_n.n.word_checks()==18
        goal_false_n.adapter_checks()
        contract['source_sha256']=sha(source)
        assert sha(HERE/'q203-no_right_n/machine.tm')=='3fec7ee81ad07f0843ba41255a075ba90fbee5a9a10863305ef3d2abb78b7e8c'
        assert sha(HERE/'no-right-n.sites.json')==PINS['no_right_n']
    elif name=='no_right_n':
        import no_right_n
        contract=no_right_n.composition(source)
        assert no_right_n.word_checks()==18
        contract['source_sha256']=sha(source)
        assert sha(HERE/'q210-dense_seed_n/machine.tm')=='c556b4cc06d593cc40965d9f7917fbd815f18ce6fe7ad573614ddcf738c32df9'
        assert sha(HERE/'dense-seed-n.sites.json')==PINS['dense_seed_n']
    elif name=='dense_seed_n':
        import dense_seed_n
        contract=dense_seed_n.composition(source)
        assert dense_seed_n.word_checks()==19
        contract['source_sha256']=sha(source)
        assert sha(HERE/'q211-guarded_n/machine.tm')=='e053fcbc9eafe63d7288f65c09856debfc7b04c7d9095a49ece1535d49bfcf9b'
        assert sha(HERE/'guarded-n.sites.json')==PINS['guarded_n']
    elif name=='guarded_n':
        import guarded_n
        contract=guarded_n.composition(source)
        assert guarded_n.word_checks()==19
        contract['source_sha256']=sha(source)
    else:
        contract=source_contract(name,source)
    raw=native_path.read_bytes()
    assert raw.startswith(b'#! start 74\n')
    table=q.pa.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n',1))
    labels=[74]+sorted({s for s,b in table}-{74})
    assert len(labels)==n and 254 not in labels
    assert set(table)=={(s,b) for s in labels for b in (0,1)}
    assert all(t in labels or t==254 for _,_,t in table.values())
    expected=json.loads((HERE/'pa-q-first-ax-bootstrap.json').read_text())
    for key in expected['used_rows']:
        assert table[tuple(key)]==q.pa.T[tuple(key)]
    state,head,tape,used=74,0,set(),set()
    for step in range(expected['steps']):
        assert state!=254
        key=state,int(head in tape)
        used.add(key)
        bit,direction,state=table[key]
        if bit:tape.add(head)
        else:tape.discard(head)
        head+=direction
    relative=sorted(i-head for i in tape)
    assert state==84 and head==expected['head']
    assert relative==expected['final_frame']['relative_ones']
    assert sorted(used)==[tuple(x) for x in expected['used_rows']]
    rows=json.loads(source.read_text())
    bits=''.join(str(int(i in relative)) for i in range(77))
    assert [i for i,(path,_,_) in enumerate(rows) if bits.startswith(path)]==[50]
    mapping={s:i for i,s in enumerate(labels)}
    mapping[254]=n
    dense=''.join(f'{mapping[s]} {b} {bit} {"R" if direction==1 else "L"} {mapping[t]}\n'
                  for s in labels for b in (0,1) for bit,direction,t in [table[s,b]]).encode()
    inverse={v:k for k,v in mapping.items()}
    for line in dense.decode().splitlines():
        s,b,bit,direction,t=line.split()
        assert table[inverse[int(s)],int(b)]==(int(bit),1 if direction=='R' else -1,inverse[int(t)])
    package=HERE/f'q{n}-{name}'
    package.mkdir(exist_ok=True)
    write_once(package/'machine.native.tm',raw)
    write_once(package/'machine.tm',dense)
    write_once(package/'source-contract.json',(json.dumps(contract,indent=2)+'\n').encode())
    commands=HERE/('prefix-seed-n-source.json' if name=='prefix_seed_n' else 'goal-false-n-source.json' if name=='goal_false_n' else 'no-right-n-source.json' if name=='no_right_n' else 'dense-seed-n-source.json' if name=='dense_seed_n' else 'guarded-n-source.json' if name=='guarded_n' else 'adjunction-source-check.json')
    calibration=HERE/('prefix-seed-n-calibration.txt' if name=='prefix_seed_n' else 'goal-false-n-calibration.txt' if name=='goal_false_n' else 'no-right-n-calibration.txt' if name=='no_right_n' else 'dense-seed-n-calibration.txt' if name=='dense_seed_n' else 'guarded-n-calibration.txt' if name=='guarded_n' else 'pa196-base-and-adjunction.txt')
    summary={'status':'RESEARCH_CON_Q_ADJUNCTION_SOURCE_RUNTIME_STARTUP_CHECKED',
             'theory':name,'states':n,'symbols':2,'dense_start':0,'dense_halt':n,
             'native_start':74,'native_halt':254,'initial_tape':'all zero',
             'source':str(source),'source_sha256':sha(source),'source_metrics':q.s.metrics(q.s.tree(rows)),
             'native_table':str(package/'machine.native.tm'),'native_sha256':sha(package/'machine.native.tm'),
             'dense_table':str(package/'machine.tm'),'dense_sha256':sha(package/'machine.tm'),
             'dense_native_identity':True,'additional_initializer_states':0,
             'source_contract':contract,
             'source_commands_receipt':str(commands),
             'source_commands_receipt_sha256':sha(commands),
             'startup':{'steps':expected['steps'],'entry_ordinal':50,'gap':77,
                        'complete_tape_head_state_and_used_rows_checked':True,
                        'logical_registers':expected['final_frame']['logical_registers'],
                        'physical_file':expected['final_frame']['physical_file']},
             'runtime':{'cases':runtime['cases_checked'],'base_gap':64,'arbitrary_additional_gap':True,
                        'native_boxes_unchanged':True,'receipt':str(runtime_path),'receipt_sha256':sha(runtime_path)},
             'calibration':str(calibration),
             'calibration_sha256':sha(calibration),
             'external_comparison':'Damnjanovic arXiv:1707.03531, section14, Q mutually interpretable with PS0 and N.',
             'Q229_preserved_summary_sha256':prior_hash,
             'scope':'Conventional ground-quotient Con(Q) calibration plus complete Python source/runtime/startup checks. '
                     'No new kernel theorem, internal PA certificate or weak-base independence result.'}
    peer=HERE.parent/'formula-encoding'/('ps0-independent-review.json' if name=='ps0' else 'n-independent-review.json')
    # The PS0 file was available at its freeze. N was independently reviewed
    # by a recorded agent message; do not change a frozen manifest merely
    # because that reviewer later chooses to emit a separate JSON receipt.
    if name=='ps0' and peer.exists():
        review=json.loads(peer.read_text())
        assert review['source_sha256']==sha(source)
        summary['independent_review']=str(peer)
        summary['independent_review_sha256']=sha(peer)
    if name=='no_right_n':
        peer_math=HERE.parent/'physical-folds'/'q210-congruence-deletion-audit.txt'
        assert sha(peer_math)=='c323342c0cf26239239bfe00972753e200673735ca0d60856c924cf474820322'
        summary['independent_mathematical_review']=str(peer_math)
        summary['independent_mathematical_review_sha256']=sha(peer_math)
    output=(json.dumps(summary,indent=2)+'\n').encode()
    write_once(package/'artifact.json',output)
    write_once(HERE/f'q{n}-{name}-summary.json',output)
    assert sha(prior)==prior_hash
    print(json.dumps({k:summary[k] for k in ('status','theory','states','source_sha256','native_sha256','dense_sha256')}))


if __name__=='__main__':main()
