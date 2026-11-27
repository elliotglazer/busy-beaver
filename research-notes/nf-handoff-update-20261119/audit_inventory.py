"""Check supplied checksums and state tables without executing archive code."""
from pathlib import Path
from hashlib import sha256
import json
import re

ROOT=Path(__file__).resolve().parent
HANDOFF=ROOT/'reference/NF_AxCount_Research_Handoff'

def digest(p):return sha256(p.read_bytes()).hexdigest()

def table(p):
    lines=p.read_text(encoding='utf-8').splitlines()
    rows={}; start=None
    for line in lines:
        if line.startswith('#! start '):start=line[9:].strip()
        if not line or line.startswith('#'):continue
        q,s,w,d,t=line.split()
        assert s in ('0','1') and w in ('0','1') and d in ('L','R')
        assert (q,s) not in rows
        rows[q,s]=(w,d,t)
    states={q for q,s in rows}
    assert len(rows)==2*len(states)
    assert all((q,s) in rows for q in states for s in ('0','1'))
    halt={t for w,d,t in rows.values()}-states
    assert len(halt)==1 and start in states
    reached=set();todo=[start]
    while todo:
        q=todo.pop()
        if q in reached or q in halt:continue
        reached.add(q)
        todo.extend(rows[q,s][2] for s in ('0','1'))
    return {'path':str(p.relative_to(ROOT)),'sha256':digest(p),'states':len(states),
            'transitions':len(rows),'graph_reachable':len(reached),'start':start,'halt':sorted(halt)}

def main():
    manifests=[];bad=[]
    for sums in sorted(ROOT.rglob('SHA256SUMS')):
        seen=set();checked=0
        for line in sums.read_text(encoding='utf-8').splitlines():
            if not line.strip():continue
            m=re.fullmatch(r'([0-9a-fA-F]{64})\s+\*?(.+)',line)
            assert m, (sums,line)
            expected,name=m.groups()
            p=(sums.parent/name).resolve()
            assert p.is_relative_to(sums.parent.resolve()),(sums,name)
            assert name not in seen
            seen.add(name)
            actual=digest(p) if p.is_file() else None
            checked+=1
            if actual!=expected.lower():bad.append({'manifest':str(sums.relative_to(ROOT)),'path':name,'expected':expected,'actual':actual})
        manifests.append({'path':str(sums.relative_to(ROOT)),'checked':checked})
    names=['data185-eight','data187-plain','data188-plain','data192-jpoint','data194']
    tables=[table(HANDOFF/name/'candidate.tm') for name in names]
    old=ROOT.parent/'nf-replication-20261119/NF_AxCount_194/candidate.tm'
    assert digest(old)==tables[-1]['sha256']
    pkg185=ROOT/'packages/NF_Eight_Row_185_Verification/NF_Eight_Row_185'
    source=json.loads((pkg185/'source-sha256.json').read_text())
    for module,expected in source.items():
        p=pkg185/'src'/(module.replace('.','/')+'.lean')
        assert digest(p)==expected,(module,expected)
    endpoints=[]
    for p,export in [
        (pkg185/'src/NF185Exact.lean','NFMachine185.halts_iff_nf_refutation'),
        (ROOT/'packages/NF_Jpoint_187_Verification/NF_Jpoint_187/nf/Counting187NF.lean','Counting187J.halts_iff_nf_refutation')]:
        endpoints.append({'path':str(p.relative_to(ROOT)),'sha256':digest(p),'export':export,
                          'declared_explicit_logical_hypotheses':0,'inspection':'source inspection; no fresh Lean build'})
    out={'manifests':manifests,'checksum_entries':sum(x['checked'] for x in manifests),
         'mismatches':bad,'tables':tables,'unchanged_194':True,'nf185_source_modules_pinned':len(source),
         'endpoint_pins':endpoints}
    (ROOT/'inventory-check.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out,indent=2))
    assert not bad

if __name__=='__main__':main()
