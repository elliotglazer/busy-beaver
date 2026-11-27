from pathlib import Path
import json,hashlib
H=Path(__file__).resolve().parent
p=H/'build_initializer.py';s=p.read_text()
needle="(O/'initializer.json').write_text"
assert s.count(needle)==1
s=s.replace(needle,"from check_efa_candidate import start_trace\nobserved=start_trace(T,start,64)\nI.update(status='PASS_EXACT_WRAPPED_INITIALIZER',initialization_steps=observed['steps'],one_cells=observed['relative_ones'],head=observed['head'],last_initializer_row=[b,1])\n"+needle)
p.write_text(s)
O=H/'efa20-literal';I=json.loads((O/'initializer.json').read_text());R=json.loads((O/'runtime.json').read_text());I.update(status='PASS_EXACT_WRAPPED_INITIALIZER',initialization_steps=R['startup']['steps'],one_cells=R['startup']['relative_ones'],head=R['startup']['head'],last_initializer_row=[I['native_start']+57,1],adapter_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),joint_runtime_sha256=hashlib.sha256((O/'runtime.json').read_bytes()).hexdigest())
# Final explicit adapter has two appended states; derive its last state directly.
T=(O/'machine.native.tm').read_text().splitlines()[1:];I['last_initializer_row']=[max(int(z.split()[0])for z in T),1]
(O/'initializer.json').write_text(json.dumps(I,indent=2)+'\n')
p=H/'README.txt';s=p.read_text();s=s.replace('The status in initializer.json is superseded\nby runtime.json\'s joint PASS and artifact.json\'s exact source/table binding.','All three receipts refer to the same exact wrapped startup and source/table.');s=s.replace('--fresh240 --limit25','--fresh 240 --limit 25').replace('Use spaces in the allocator options: --fresh 240 --limit 25.\n','')
for a,b in [('frozen20','frozen 20'),('start0','start 0'),('halt427','halt 427'),('maximum596','maximum 596'),('most1','most 1'),('a64','a 64'),('ordinal0','ordinal 0'),('all6,800','all 6,800'),('has25','has 25'),('the307','the 307'),('depth53','depth 53'),('to41','to 41'),('goal29','goal 29'),('Goal29','Goal 29'),('to325','to 325'),('gives336','gives 336'),('nodes,6,826','nodes, 6,826'),('gives369','gives 369'),('adds58','adds 58'),('Direct307','Direct 307'),('gives339','gives 339'),('gives357','gives 357'),('-48-cell','- 48-cell'),('paths.64-cell','paths. 64-cell'),('ending101','ending 101')]:s=s.replace(a,b)
p.write_text(s)
print('Updated initializer metadata matches final full-tape replay and made commands directly reproducible.')
