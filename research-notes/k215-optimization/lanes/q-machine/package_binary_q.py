"""Freeze checked binaryQ197; bind the existing complete runtime/startup checks."""
from pathlib import Path
import hashlib
import json
import binary_formula_n as b
from package_q233 import write_once
HERE=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    source=HERE/'binary-formula-n.sites.json'
    allocation=HERE/'binary-formula-n-allocation'
    native=allocation/'candidate.native.tm'
    assert sha(source)=='d0932824189b8687463049cf2455f62e3732d947848b8d6b405355544091ec0c'
    assert sha(native)=='d026e13f7b03696dedc4a872edb7c79246b5349705311944c2acb8c1495ee405'
    runtime=json.loads((allocation/'runtime64.json').read_text())
    startup=json.loads((allocation/'startup.json').read_text())
    assert runtime['status']=='PASS' and runtime['states']==197
    assert runtime['cases_checked']==runtime['expected_cases']==3398
    assert not runtime['native_box_mismatches'] and runtime['max_extra']==1
    assert startup['status']=='PASS_FRESH_BINARY_BLANK_STARTUP'
    assert startup['no_prior_AX_execution'] and startup['final_frame']['site']==50
    assert startup['final_frame']['logical_registers']==[4,0,0,0,0,0,0,0,0]
    assert startup['final_frame']['gap_marker']>=64
    for r in (runtime,startup):
        assert r['source_sha256']==sha(source) and r['table_sha256']==sha(native)
    contract=b.composition(json.loads(source.read_text()))
    assert b.word_checks()==19
    raw=native.read_bytes()
    table=b.q.pa.b.read_table(raw.replace(b'#! start 74\n',b'#! start 0\n',1))
    labels=[74]+sorted({s for s,bit in table}-{74})
    assert len(labels)==197 and set(table)=={(s,bit) for s in labels for bit in (0,1)}
    mapping={s:i for i,s in enumerate(labels)}
    mapping[254]=197
    inverse={v:k for k,v in mapping.items()}
    dense=''.join(f'{mapping[s]} {bit} {v} {"R" if d==1 else "L"} {mapping[t]}\n'
                  for s in labels for bit in (0,1) for v,d,t in [table[s,bit]]).encode()
    for line in dense.decode().splitlines():
        s,bit,v,d,t=line.split()
        assert table[inverse[int(s)],int(bit)]==(int(v),1 if d=='R' else -1,inverse[int(t)])
    reached={74}
    while True:
        new=reached|{t for s in reached if s!=254 for bit in (0,1) for _,_,t in [table[s,bit]]}
        if new==reached:break
        reached=new
    assert reached-{254}==set(labels)
    assert sha(HERE/'q198-prefix_seed_n/machine.tm')=='a677ef92ad229bb2d77d191483a0c307f487c35965fa65bc32de5093a182d961'
    package=HERE/'q197-binary_formula_n'
    package.mkdir(exist_ok=True)
    write_once(package/'machine.native.tm',raw)
    write_once(package/'machine.tm',dense)
    references=[source,HERE/'binary_formula_n.py',HERE/'binary-formula-n-source.json',
                allocation/'runtime64.json',allocation/'startup.json',
                HERE.parent/'integration/q-binary-formula-proposal.txt',
                HERE.parent/'physical-folds/q-binary-formula-audit.txt']
    summary={'status':'RESEARCH_CON_Q_BINARY_FORMULA_SOURCE_RUNTIME_STARTUP_CHECKED',
             'states':197,'symbols':2,'dense_start':0,'dense_halt':197,'native_start':74,'native_halt':254,
             'source_sha256':sha(source),'native_sha256':sha(native),'dense_sha256':sha(package/'machine.tm'),
             'source_metrics':b.q.s.metrics(b.q.s.tree(json.loads(source.read_text()))),
             'source_contract':contract,'runtime_cases':3398,'startup_steps':startup['steps'],
             'startup_gap':startup['final_frame']['gap_marker'],'full_fresh_startup_frame_checked':True,
             'references':[{'path':str(path),'sha256':sha(path)} for path in references],
             'scope':'Conventional finite-refutation calibration and Python source/runtime/startup checks; no new kernel or internal PA certificate.'}
    out=(json.dumps(summary,indent=2)+'\n').encode()
    write_once(package/'artifact.json',out)
    write_once(HERE/'q197-binary_formula_n-summary.json',out)
    print(json.dumps({k:summary[k] for k in ('states','source_sha256','native_sha256','dense_sha256','startup_steps','startup_gap')}))

if __name__=='__main__':main()
