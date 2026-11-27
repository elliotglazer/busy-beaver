from pathlib import Path
import sys,json,hashlib,re
HERE=Path(__file__).resolve().parent;sys.path.insert(0,str(HERE.parent/'pra-machine'))
from counter_initializer_block import compile_initializer
from blank_initializer import read_table
K=read_table(HERE/'efa20-cc2-corrected.native.tm')
native,binary,I=compile_initializer(K)
# The wrapper enters C0 under root1. The shared counter initializer emits root0.
# Change only its final entry through two explicit states that write bit1 and
# restore the head at the same source-frame origin.
T={}
for line in native.decode().splitlines()[1:]:
 q,b,w,d,n=line.split();T[int(q),int(b)]=(int(w),1 if d=='R'else-1,int(n))
last=tuple(I['last_initializer_row']);assert T[last]==(1,1,84)
a=max(q for q,b in T)+1;b=a+1;T[last]=(1,1,a)
for bit in(0,1):T[a,bit]=(1,-1,b);T[b,bit]=(1,1,84)
assert all(T[k]==v for k,v in K.items())
start=I['native_start'];labels=[start]+sorted({q for q,bit in T}-{start});dense={q:i for i,q in enumerate(labels)};dense[254]=len(labels)
native=(f'#! start {start}\n'+''.join(f'{q} {bit} {w} {"R"if d==1 else"L"} {n}\n'for(q,bit),(w,d,n)in sorted(T.items()))).encode()
binary=''.join(f'{dense[q]} {bit} {w} {"R"if d==1 else"L"} {dense[n]}\n'for q in labels for bit in(0,1)for w,d,n in[T[q,bit]]).encode()
O=HERE/'efa20-literal';O.mkdir(exist_ok=False);(O/'machine.native.tm').write_bytes(native);(O/'machine.tm').write_bytes(binary)
I.update(status='PENDING_JOINT_REPLAY',states=len(labels),initializer_states=I['initializer_states']+2,wrapped_entry_path='1'+'0'*63,changed_runtime_rows=[],counter_initializer_sha256=hashlib.sha256((HERE.parent/'pra-machine/counter_initializer_block.py').read_bytes()).hexdigest(),adapter_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),native_sha256=hashlib.sha256(native).hexdigest(),dense_sha256=hashlib.sha256(binary).hexdigest(),scope='Counter initializer plus two-state root1 entry; exact complete blank frame and all-source runtime checked separately.')
from check_efa_candidate import start_trace
observed=start_trace(T,start,64)
I.update(status='PASS_EXACT_WRAPPED_INITIALIZER',initialization_steps=observed['steps'],one_cells=observed['relative_ones'],head=observed['head'],last_initializer_row=[b,1])
(O/'initializer.json').write_text(json.dumps(I,indent=2)+'\n');print(json.dumps({k:I[k]for k in('states','initializer_states','native_start','native_sha256','dense_sha256')}))
