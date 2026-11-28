"""Independent isolated reconstruction and quotient audit for Q91384."""
from pathlib import Path
import argparse,hashlib,json,subprocess,sys,tempfile

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--packet',type=Path,required=True);ap.add_argument('--source',type=Path,required=True);ap.add_argument('--node',required=True);ap.add_argument('--output',type=Path,required=True);args=ap.parse_args()
    src=args.packet;old=args.source;manifest=json.loads((src/'Q-SMALL-MANIFEST.json').read_text());scratch=Path(tempfile.mkdtemp(prefix='q91384-review-'));dst=scratch/'b-bb100000-20261127';donor=scratch/'q105611-b-sh-20261127';dst.mkdir();donor.mkdir()
    for base,copy,entries in [(src,dst,manifest['files']),(old,donor,manifest['sourceFiles'])]:
        for name,e in entries.items():
            data=(base/name).read_bytes();assert len(data)==e['bytes'] and hashlib.sha256(data).hexdigest()==e['sha256'],name
            target=copy/name;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(data)
    results=[]
    for binary,script in [(sys.executable,'quotient_stack_program.py'),(args.node,'build_q_small.mjs')]:
        r=subprocess.run([binary,str(dst/script)],cwd=dst,capture_output=True,text=True,timeout=240);assert r.returncode==0,(script,r.stderr[-3000:]);results.append({'script':script,'result':json.loads(r.stdout)})
    header=(donor/'efa1988-20261127/backend/research/header.mjs').as_uri();stored=(donor/'efa1988-20261127/backend/stored.mjs').as_uri()
    js='import {readFileSync,writeFileSync} from "node:fs";\nimport {headerMachine} from '+json.dumps(header)+';\nimport {blockLoader} from '+json.dumps(stored)+';\nconst vm=JSON.parse(readFileSync("q_reduced_vm.json"));const h=headerMachine(vm,"group","decode");const l=blockLoader(h.table,Array(vm.stacks+1).fill(1),14);writeFileSync("root-raw-actions.json",JSON.stringify(Array.from(l.table)));\n'
    (dst/'root-emit-raw.mjs').write_text(js,encoding='utf-8');r=subprocess.run([args.node,str(dst/'root-emit-raw.mjs')],cwd=dst,capture_output=True,text=True,timeout=240);assert r.returncode==0,r.stderr[-3000:]
    oldvm=json.loads((donor/'q218-baseline-20261127/q_verifier_vm.json').read_text());newvm=json.loads((dst/'q_reduced_vm.json').read_text());vmap=json.loads((dst/'q_vm_quotient_map.json').read_text());reach={oldvm['start']};todo=list(reach)
    while todo:
        i=todo.pop();row=oldvm['program'][i];cut=3 if row[0]=='push' else 2
        for q in row[cut:]:
            if q!='HALT' and q not in reach:reach.add(q);todo.append(q)
    assert {i for i,x in enumerate(vmap) if x>=0}==reach
    assert set(vmap[i] for i in reach)==set(range(len(newvm['program'])))
    for i in reach:
        row=oldvm['program'][i];cut=3 if row[0]=='push' else 2;assert row[0] in ('push','pop')
        expected=row[:cut]+[q if q=='HALT' else vmap[q] for q in row[cut:]];assert expected==newvm['program'][vmap[i]],i
    for key in ['start','phase','reject','trampoline','trampolinePop']:assert vmap[oldvm[key]]==newvm[key]
    for key in ['stacks','candidate']:assert oldvm[key]==newvm[key]
    raw=json.loads((dst/'root-raw-actions.json').read_text());actions=json.loads((dst/'q_small.actions.json').read_text());pmap=json.loads((dst/'q_physical_quotient_map.json').read_text());n=len(raw)//2;m=len(actions)//2
    assert len(pmap)==n+1 and pmap[0]==0 and pmap[n]==m and m==91384
    reachp={0};todo=[0]
    while todo:
        i=todo.pop()
        for bit in (0,1):
            q=raw[2*i+bit]>>2
            if q<n and q not in reachp:reachp.add(q);todo.append(q)
    domain={i for i in range(n) if pmap[i]>=0}
    assert reachp<=domain
    assert set(pmap[i] for i in domain)==set(range(m))
    for i in domain:
        assert 0<=pmap[i]<m
        for bit in (0,1):
            a=raw[2*i+bit];b=actions[2*pmap[i]+bit];assert (a&3)==(b&3) and pmap[a>>2]==(b>>2),(i,bit)
    lines=(dst/'q_small.tm').read_text().splitlines();assert len(lines)==2*m
    for idx,line in enumerate(lines):
        q,read,write,direction,target=line.split();a=actions[idx];assert [int(q),int(read),int(write),direction,int(target)]==[idx//2,idx%2,a&1,'R' if a&2 else 'L',a>>2]
    cfg=json.loads((dst/'q_small.json').read_text())['layout'];ones=set();state=0;head=0
    for _ in range(cfg['initializer']):
        assert state<m;a=actions[2*state+int(head in ones)]
        if a&1:ones.add(head)
        else:ones.discard(head)
        head+=1 if a&2 else -1;state=a>>2
    expected=set(range(-615,-576));expected|={cfg['home']-3-i for i in range(cfg['header_width']) if cfg['last_address']>>i&1};expected|={cfg['home']+2*i+1 for i in range(cfg['stacks']+1)}
    assert state==cfg['phase'] and head==cfg['head'] and ones==expected
    i=next(iter(domain));a=raw[2*i];b=actions[2*pmap[i]]^1;assert (a&3)!=(b&3)
    for base,copy,entries in [(src,dst,manifest['files']),(old,donor,manifest['sourceFiles'])]:
        for name,e in entries.items():assert sha(base/name)==e['sha256'] and sha(copy/name)==e['sha256'],name
    report={'status':'PASS','scope':'Independent reconstruction, VM congruence, physical congruence and complete L0 replay; paper SH transfer reviewed separately','manifest_sha256':sha(src/'Q-SMALL-MANIFEST.json'),'runs':results,'independent':{'reachable_old_vm':len(reach),'new_vm':len(newvm['program']),'raw_physical':n,'reachable_raw_physical':len(reachp),'mapped_domain':len(domain),'unreachable_preimages_in_reachable_classes':len(domain-reachp),'working_states':m,'physical_map_rows_checked':2*len(domain),'printed_rows_checked':len(lines),'initializer_steps':cfg['initializer'],'full_tape_and_head_match':True,'first_write_corruption_rejected':True},'all_twenty_original_and_copy_pins_preserved':True,'audit_correction':'An earlier coordinator check incorrectly required mapped domain to equal raw reachability. Fifteen unreachable preimages belong to reachable equivalence classes. This audit requires reachability inclusion and verifies transition closure on every mapped state.'}
    args.output.parent.mkdir(parents=True,exist_ok=True);args.output.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8');print(json.dumps(report))
if __name__=='__main__':main()
