"""Emit only the exact Q218 sparse table and finite native-box prerequisites."""
from pathlib import Path
import hashlib, json, re, datetime
HERE=Path(__file__).resolve().parent
LANE=HERE.parent
ROOT=LANE.parents[2]
NATIVE=LANE/'q-full218/machine.native.tm'
PIN='c9f62f6f88158b5c64a40d0b699f9313e19ea14a9c81e6a85f74502088970b8f'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(NATIVE)==PIN
rows={};start=None
for line in NATIVE.read_text().splitlines():
    if line.startswith('#! start '): start=int(line.split()[-1]);continue
    if not line.strip() or line.startswith('#'):continue
    q,b,w,d,t=line.split();q,b,w,t=map(int,(q,b,w,t))
    assert b in(0,1)and w in(0,1)and d in('L','R')and(q,b)not in rows
    rows[q,b]=(w,d=='R',t)
labels=sorted({q for q,b in rows})
assert start==74 and len(labels)==218 and len(rows)==436
assert all((q,b)in rows for q in labels for b in(0,1))
assert 254 not in labels
assert all(t in labels or t==254 for w,d,t in rows.values())
assert rows[198,0]==(1,False,40)
boolstr=lambda b:'true'if b else'false'
def row(t):return 'some ('+', '.join([boolstr(t[0]),boolstr(t[1]),str(t[2])])+')'
def tree(qs,depth):
    ind='  '*depth
    if len(qs)==1:
        q=qs[0]
        return [ind+f'if q = {q} then',ind+'  if read then '+row(rows[q,1])+' else '+row(rows[q,0]),ind+'else none']
    k=len(qs)//2
    return [ind+f'if q < {qs[k]} then']+tree(qs[:k],depth+1)+[ind+'else']+tree(qs[k:],depth+1)
header='''module
public import M6.Native

/-!
The exact Q218 table in its sparse native control labels.

Input: q-full218/machine.native.tm, SHA256
c9f62f6f88158b5c64a40d0b699f9313e19ea14a9c81e6a85f74502088970b8f.
Direction true means right, matching M6.Zip. Missing rows return none.
The finite engine agreement below reuses only M6.Native.boxLemmas.
It does not establish source simulation, reachability, or nonhalting.
-/

@[expose] public section
namespace Q218.Table
open M6.Zip

/-- The 436 literal transitions of Q218; labels are not densely renumbered. -/
def machine : TMN := fun q read =>
'''
working=[start]+[q for q in labels if q!=start]
footer='''

/-- The 218 listed working labels, with the input start label first. -/
def workingLabels : List Nat := ['''+', '.join(map(str,working))+''']

/-- Blank-tape starting state in the native table. -/
def start : Nat := 74

/-- Shared engine root state, not the blank-tape starting state. -/
def root : Nat := 84

/-- Terminal target of the native table. -/
def halt : Nat := 254

theorem working_count : workingLabels.length = 218 := by decide +kernel

theorem terminal_row (b : Bool) : machine 254 b = none := by cases b <;> rfl

/-- The exact finite row agreement required by the generic engine theorem. -/
theorem native_agree_rows :
    M6.Native.AgreeRows machine M6.Reference230.tm230 M6.Native.boxRows := by
  decide +kernel

/-- The native increment appends a one-valued spare cell. -/
theorem native_inc_tail : M6.Native.IncTail1 machine := by rfl

/-- All-natural mark, increment, and decrement contracts for this literal table. -/
theorem native_boxes : M6.Runtime.BoxLemmas machine :=
  M6.Native.boxLemmas native_agree_rows native_inc_tail

end Q218.Table
'''
text=header+'\n'.join(tree(labels,1))+footer
# Literal roundtrip reads only complete leaf clauses from the emitted source.
pattern=r'if q = (\d+) then\s+if read then some \((true|false), (true|false), (\d+)\) else some \((true|false), (true|false), (\d+)\)\s+else none'
recovered={}
for q,w1,d1,t1,w0,d0,t0 in re.findall(pattern,text):
    q=int(q)
    recovered[q,1]=(int(w1=='true'),d1=='true',int(t1))
    recovered[q,0]=(int(w0=='true'),d0=='true',int(t0))
assert recovered==rows
out=HERE/'Q218/Table.lean';out.parent.mkdir(parents=True,exist_ok=True)
out.write_text(text,encoding='utf-8')
audit=HERE/'Audit.lean'
audit.write_text('''module
public import Q218.Table
#print axioms Q218.Table.working_count
#print axioms Q218.Table.terminal_row
#print axioms Q218.Table.native_agree_rows
#print axioms Q218.Table.native_inc_tail
#print axioms Q218.Table.native_boxes
''',encoding='utf-8')
# Check the exact finite engine premise independently as literal data.
base=ROOT/'lanes/bb196-lean-build/pa196'
ref=base/'M6/Reference230.lean'
s=ref.read_text(encoding='utf-8').split('def table230 : List (Row × Row) := [',1)[1].split('def tm230',1)[0]
pr=re.findall(r'\(some \((true|false), (true|false), (\d+)\), some \((true|false), (true|false), (\d+)\)\)',s)
assert len(pr)==230
states=[0,1,2,3,16,22,25,32,33,36,40,48,51,54,55,60,64,66,74,94,97,113,198]
engine=[(q,b)for q in states for b in(0,1)if b or q not in(113,198)]
assert len(engine)==44
for q,b in engine:
    r=pr[q][3*b:3*b+3]
    assert rows[q,b]==(int(r[0]=='true'),r[1]=='true',int(r[2]))
imports=[base/'M6/Native.lean',base/'M6/Runtime.lean',ref,base/'M6/Zip.lean',base/'lean-toolchain']
metadata={
 'status':'AUTHORED_NOT_COMPILED',
 'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'module':'Q218.Table','public_imports':['M6.Native'],
 'native_source':str(NATIVE.relative_to(ROOT)),'native_sha256':PIN,
 'states_listed':218,'literal_transition_rows':436,'finite_engine_rows_checked':44,
 'start':74,'root':84,'halt':254,'direction_true':'R',
 'frame_width_for_next_wrapper':38,
 'frame_scope':'No frame theorem or runtime wrapper is asserted by this table-only module.',
 'exports':['Q218.Table.machine','Q218.Table.workingLabels','Q218.Table.start','Q218.Table.root','Q218.Table.halt','Q218.Table.working_count','Q218.Table.terminal_row','Q218.Table.native_agree_rows','Q218.Table.native_inc_tail','Q218.Table.native_boxes'],
 'table_lean_sha256':sha(out),'audit_lean_sha256':sha(audit),'generator_sha256':sha(Path(__file__)),
 'input_pins':{str(p.relative_to(ROOT)):sha(p)for p in imports},
 'source_audit':{'literal_roundtrip_rows':len(recovered),'no_sorry_admit_axiom':not re.search(r'\b(sorry|admit|axiom)\b',text)},
 'validation_remaining':'Root must compile Q218.Table and Audit.lean with pinned Lean4.35/M6 cache, inspect complete axiom audit; no local build was run.',
 'next_consumption':'Q218 RuntimeContracts.sound from exec_sound, then exact source frames, instruction certificates, and sparse/dense correspondence.'}
assert metadata['source_audit']['no_sorry_admit_axiom']
(HERE/'table-handoff.json').write_text(json.dumps(metadata,indent=2)+'\n',encoding='utf-8')
print(json.dumps({k:metadata[k] for k in ['status','table_lean_sha256','audit_lean_sha256','generator_sha256','states_listed','literal_transition_rows','finite_engine_rows_checked']}))
print('table_bytes',out.stat().st_size)
print('handoff_sha256',sha(HERE/'table-handoff.json'))