"""Compare the new executable-window backend on equivalent Boolean wrappers."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import hashlib,json,os,runpy,sys,tempfile
import wrappers
import rank,check_formula
root=Path(__file__).resolve().parent
backend=os.environ.get('RANK_BACKEND','window')
os.environ['RANK_BACKEND']=backend
out=root/'normalized';out.mkdir(exist_ok=True)
best=None;results=[];selector=sys.argv[1] if len(sys.argv)>1 else None
with tempfile.TemporaryDirectory() as scratch:
    rank.HERE=Path(scratch)
    for name,t in wrappers.targets():
        if selector and name!=selector:continue
        rank.TARGET=check_formula.TARGET=t;sys.argv[1:]=['cached']
        with redirect_stdout(StringIO()):runpy.run_path(str(root/'build.py'),run_name='__main__')
        r=json.loads((rank.HERE/f'transitive-{backend}-receipt.json').read_text())
        results.append([name,r['states']])
        if best is None or best>r['states']:
            best=r['states'];table=(rank.HERE/f'transitive-{backend}-candidate.tm').read_bytes()
            assert hashlib.sha256(table).hexdigest()==r['sha256']
            (out/f'{backend}-wrapper.tm').write_bytes(table)
            (out/f'{backend}-wrapper-receipt.json').write_text(json.dumps(dict(r,wrapper=name),indent=2)+'\n')
            print(name,best,flush=True)
assert results
if not selector:(out/f'{backend}-wrapper-sweep.json').write_text(json.dumps(results,indent=2)+'\n')

