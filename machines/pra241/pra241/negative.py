"""Reject a changed accepting action through actual symbolic execution on both matched tables."""
from pathlib import Path
import shutil,subprocess,sys,tempfile,json
here=Path(__file__).resolve().parent
def change(p,old,new):
 data=p.read_bytes();assert data.count(old)==1,(p,old);p.write_bytes(data.replace(old,new))
with tempfile.TemporaryDirectory()as tmp:
 box=Path(tmp);work=box/'pra241';work.mkdir()
 shutil.copytree(here.parent/'pra243'/'native',box/'pra243'/'native')
 for n in ('machine.tm','edited-native.tm','check.py'):shutil.copyfile(here/n,work/n)
 dense=(work/'machine.tm').read_text().splitlines()
 halted=[l.split() for l in dense if l.split()[-1]=='241'];assert len(halted)==1
 q,b,w,d,t=halted[0];assert (b,w,d)==('1','1','R')
 change(work/'machine.tm',(' '.join(halted[0])).encode(),(' '.join([q,b,w,d,q])).encode())
 change(work/'edited-native.tm',b'68 1 1 R 254',b'68 1 1 R 68')
 old=b'assert table==reference|edit and len([k for k in reference if reference[k]!=table[k]])==6'
 change(work/'check.py',old,b'assert table==reference|edit|{(68,1):(1,1,68)}')
 run=subprocess.run([sys.executable,'-B',str(work/'check.py')],capture_output=True,text=True)
 assert run.returncode!=0 and 'in coeff' in run.stderr and 'assert br and br[0]==j' in run.stderr,run.stderr[-1200:]
 print(json.dumps({'changed_dense_halt_row':int(q),'changed_native_halt_row':68,'semantic_rejection':'entered a marked decrement with no decrement branch annotation'}))
