"""Rebuild the radius-five and radius-ten finite search receipts in scratch space."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SEARCH = HERE/'search'

def run(args, root):
    subprocess.run(args, cwd=root, check=True)

with TemporaryDirectory() as temporary:
    root = Path(temporary)
    for src in SEARCH.iterdir():
        shutil.copyfile(src, root/src.name)
    shutil.copyfile(HERE/'machine/source.sites.json', root/'source.sites.json')
    run([sys.executable, '-B', 'short.py', '6'], root)
    assert json.loads((root/'macro-options.json').read_bytes()) == json.loads((SEARCH/'macro-options.json').read_bytes())
    run([sys.executable, '-B', 'scenarios.py', '.'], root)
    for discover, radius, options, saved in (
        ('options.cjs', '5', 'guarded-options.json', 'finite-combinations.json'),
        ('deep.cjs', '10', 'sample-options-deep.json', 'radius10-results.json'),
    ):
        run(['node', discover, radius], root)
        if options != 'guarded-options.json':
            shutil.copyfile(root/options, root/'guarded-options.json')
        run([sys.executable, '-B', 'joint.py'], root)
        run(['node', 'combinations.cjs', '.'], root)
        result=json.loads((root/'finite-combinations.json').read_bytes())
        assert result == json.loads((SEARCH/saved).read_bytes())
        print(radius, sum(v['ex'] for v in result.values()), 'candidates', sum(v['pass'] for v in result.values()), 'passed')
