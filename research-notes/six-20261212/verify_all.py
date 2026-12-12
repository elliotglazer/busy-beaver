"""Use Python 3.10+ with assertions enabled. See INPUTS.md for the two paths.
Replays execute pinned predecessor code. No network needed. The optional Lean
files and the mathematical arguments are outside this finite comparison.
"""
from pathlib import Path
from hashlib import sha256
import argparse, json, os, subprocess, sys
if not __debug__ or sys.version_info<(3,10):
    raise RuntimeError("Use Python 3.10+ with assertions enabled")
HERE=Path(__file__).resolve().parent
ENTRIES=(
    ('AxCount169',169,'machine.tm'),
    ('CS180',180,'machine.tm'),
    ('Z212',212,'Z212.tm'),
    ('I3-275',275,'machine.tm'),
    ('Reinhardt285',285,'machine.tbl'),
    ('Berkeley450',450,'machine.tm'),
)
def digest(path):return sha256(path.read_bytes()).hexdigest()
def integrity():
    names=set()
    for line in (HERE/'SHA256SUMS').read_text(encoding='utf-8').splitlines():
        h,name=line.split('  ',1)
        assert name not in names and (HERE/name).resolve().is_relative_to(HERE)
        assert digest(HERE/name)==h,'Checksum mismatch in '+name
        names.add(name)
    files={x.relative_to(HERE).as_posix()for x in HERE.rglob('*') if x.is_file() and x!=HERE/'SHA256SUMS'
            and '__pycache__' not in x.parts and not any(k.startswith('.') for k in x.relative_to(HERE).parts)}
    assert files.issubset(names),files-names
def table(file,n):
    lines=file.read_text(encoding='ascii').splitlines()
    slots={}
    def add(q,b,w,d,z):
        assert 0<=q<n and b in (0,1) and (q,b)not in slots
        assert w in (0,1)and d in ('R','L')and 0<=z<=n
        slots[q,b]=z
    if file.suffix=='.tbl':
        for q,line in enumerate(lines):
            assert len(line.split())==2
            for b,t in enumerate(line.split()):
                if t=='---':add(q,b,0,'R',n)
                else:add(q,b,int(t[0]),t[1],int(t[2:]))
    else:
        for line in lines:
            if line.startswith('#!'):assert line=='#! start 0';continue
            q,b,w,d,z=line.split()
            add(int(q),int(b),int(w),d,int(z))
    assert len(slots)==2*n
    nodes=[0];seen={0}
    for q in nodes:
        for b in (0,1):
            z=slots[q,b]
            if z<n and z not in seen:
                nodes.append(z);seen.add(z)
    assert len(seen)==n,(file,len(seen))
    exits=[list(x)for x,y in sorted(slots.items())if y==n]
    assert exits
    return {'states':n,'binary_cases':len(slots),'reachable_in_directed_graph':len(seen),
            'halt_cases':exits,'sha256':digest(file)}
def run(folder,script,*args):
    env=dict(os.environ,PYTHONDONTWRITEBYTECODE="1",PYTHONUTF8="1")
    proc=subprocess.run([sys.executable,'-B',script,*map(str,args)],cwd=HERE/folder,
                        text=True,capture_output=True,env=env,encoding='utf-8')
    if proc.returncode:
        print(proc.stdout,file=sys.stderr)
        print(proc.stderr,file=sys.stderr)
        raise RuntimeError(f'{folder}/{script} failed')
    return proc.stdout.strip()
def check(folder,args):
    data=args.nf_dir
    if folder in ('AxCount169','CS180'):
        name='AxCount_170' if folder=='AxCount169' else 'CS_181'
        v=json.loads(run(folder,'verify.py',data/f'NF_{name}_Verification_2026-12-02.zip'))
        assert v['status']=='PASS' and v==json.loads((HERE/folder/'verified.json').read_bytes())
        return 'verified.json'
    if folder=='I3-275':
        r=run(folder,'verify.py',HERE/folder/'i3-276.tm')
        assert r.count('Source graph matched:')==2
        x=json.loads(run(folder,'independent.py','i3-276.tm','machine.tm'))
        assert x['status']=='PASS'
        return {'program':r.splitlines(),'check':x}
    if folder=='Berkeley450':
        raw=run(folder,'check.py')
        v=json.loads(raw[raw.index('{'):])
        assert v==json.loads((HERE/folder/'receipt.json').read_bytes())
        log=run(folder,'independent.py','.')
        return {'reference':'receipt.json','independent':log.splitlines()}
    source=args.z_source if folder=='Z212' else args.reinhardt_source
    if folder=='Z212':
        v=json.loads(run(folder,'check.py',source))
        assert v==json.loads((HERE/folder/'verification.json').read_bytes())
        return 'verification.json'
    log=run(folder,'verify.py',source)
    assert log.endswith('PASS')
    return log.splitlines()
def replay(args):
    integrity()
    results={folder:table(HERE/folder/file,n) for folder,n,file in ENTRIES}
    print('Verified package checksums and six literal transition tables.',file=sys.stderr,flush=True)
    saved=json.loads((HERE/'replay.json').read_bytes())
    if args.tables_only:
        for key,report in results.items():
            assert report=={k:v for k,v in saved['results'][key].items() if k!='checks'},key
        return {'status':'TABLES ONLY','results':results}
    for folder in ('I3-275','Reinhardt285','Z212','Berkeley450','AxCount169','CS180'):
        results[folder]['checks']=check(folder,args)
        print(folder,'PASS',file=sys.stderr,flush=True)
    report={'status':'PASS','total_states':sum(r['states']for r in results.values()),'results':results}
    assert report==saved,'Replay does not match replay.json'
    return report

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tables-only',action='store_true',help='Check the manifest and six tables without predecessor packages')
    parser.add_argument('--nf-dir',type=Path,help='Directory with the two pinned NF verification ZIPs')
    parser.add_argument('--reinhardt-source',type=Path,help='Path to reinhardt-287-336-milestones')
    parser.add_argument('--z-source',type=Path,default=HERE.parent,help='Path to research-notes (default: repository copy)')
    args=parser.parse_args()
    if not args.tables_only:
        for path in [args.nf_dir,args.reinhardt_source,args.z_source]:
            if path is None or not path.is_dir():
                parser.error('Supply the two predecessor directories as described in INPUTS.md or use --tables-only')
        args.nf_dir=args.nf_dir.resolve()
        args.reinhardt_source=args.reinhardt_source.resolve()
        args.z_source=args.z_source.resolve()
    print(json.dumps(replay(args),indent=2,sort_keys=True))
