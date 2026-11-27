from pathlib import Path
import re,json,hashlib
H=Path(__file__).resolve().parent;WS=H/'pa196';project={}
for root in [WS,WS/'vendor/Foundation']:
 for p in root.rglob('*.lean'):
  if root==WS and 'vendor' in p.relative_to(root).parts:continue
  project['.'.join(p.relative_to(root).with_suffix('').parts)]=p
imports={}
for n,p in project.items():
 vals=[]
 for line in p.read_text(encoding='utf-8-sig').splitlines():
  m=re.match(r'^\s*(?:(?:public|meta)\s+)*import\s+(.+)',line)
  if m:vals.extend(x for x in m.group(1).split('--',1)[0].split() if re.match(r'^[A-Za-z_][A-Za-z_0-9.]*$',x))
 imports[n]=vals
seen=set();external=set();order=[]
def visit(n):
 if n in seen:return
 seen.add(n)
 if n not in project:external.add(n);return
 for m in imports[n]:visit(m)
 order.append(n)
for n in ['PA196.Arithmetic.Machine.Exact.PAStepSemantics','PA196.Arithmetic.Machine.Exact.PAHaltingFormula']:visit(n)
result={'targets':['PA196.Arithmetic.Machine.Exact.PAStepSemantics','PA196.Arithmetic.Machine.Exact.PAHaltingFormula'],'foundation':sum(n.startswith('Foundation.') for n in order),'project':sum(not n.startswith('Foundation.') for n in order),'external':sorted(external),'order':order}
(H/'bridge-readiness.json').write_text(json.dumps(result,indent=2)+'\n')
print({k:v for k,v in result.items() if k not in ('order','external')});print('external',len(external))
root=H.parent.parent
files={'_OmegaProbe.lean':root/'lanes/bb196-lean-weak-theory/_OmegaProbe.lean','DefinitionsProposal.lean':root/'lanes/bb196-lean-bb-bridge/DefinitionsProposal.lean','LiteralStandardStep.lean':root/'lanes/bb196-lean-bb-bridge/LiteralStandardStep.lean','LiteralFiniteTrace.lean':root/'lanes/bb196-lean-bb-bridge/LiteralFiniteTrace.lean','GenericStep.lean':root/'lanes/integration/bb196-lean/GenericStep.lean'}
print([(n,p.stat().st_size,hashlib.sha256(p.read_bytes()).hexdigest()) for n,p in files.items()])
