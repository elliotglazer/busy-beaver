"""Build a local theorem against the pinned upstream Meredith basis."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory
import os, hashlib, subprocess

REV = '5a58ed23d817e2ba28cb8ed06647ce66de36041e'
BLOB = '08379b76e913446811efe9ef6ef901d41faba338'
MODULE = Path('Turing/Calculus/RelationEquations/Meredith.lean')
HERE = Path(__file__).resolve().parent

def check(repo, lean, source=None):
    data = (Path(source).read_bytes() if source else
            subprocess.check_output(['git','-C',str(repo),'--no-lazy-fetch','show',REV+':'+MODULE.as_posix()]))
    if hashlib.sha1(b'blob '+str(len(data)).encode()+b'\x00'+data).hexdigest()!=BLOB:
        raise ValueError('Unexpected upstream Meredith.lean bytes')
    with TemporaryDirectory() as tmp:
        p=Path(tmp)
        (p/MODULE.parent).mkdir(parents=True)
        (p/MODULE).write_bytes(data)
        probe = b'\n#print axioms I3Audit.Algebra.preservation\n#print axioms I3Audit.Algebra.packed_iff\n'
        (p/'Bridge.lean').write_bytes((HERE/'Bridge.lean').read_bytes()+probe)
        cmd=[lean,'-j1','-DwarningAsError=true']
        def call(*args):
            subprocess.run(cmd+list(args),cwd=p,env=dict(os.environ,LEAN_PATH=tmp),check=True)
        call('-o',str(MODULE.with_suffix('.olean')),str(MODULE))
        call('Bridge.lean')

if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('repo',nargs='?',default='.')
    cli.add_argument('--lean',default='lean')
    cli.add_argument('--source',help='alternative local copy of the pinned Meredith.lean')
    opt=cli.parse_args()
    check(opt.repo,opt.lean,opt.source)

