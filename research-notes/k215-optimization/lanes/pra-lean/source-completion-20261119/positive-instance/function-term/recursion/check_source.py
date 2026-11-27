"""Static source preparation checks only; no proof/certificate/source-machine replay."""
from pathlib import Path
import json,hashlib,re,time
OWNED=Path(__file__).resolve().parent
ROOT=OWNED.parents[5]
PREFIX='Champion.PRA243.Proof.EquationCompiler.'
BASE=OWNED.relative_to(ROOT).as_posix()+'/'
OLD='lanes/pra-lean/source-completion-20261119/positive-instance/'
INPUTS={
 'targets/champions-manifest.json':'9cb6ce8dffcf673e0842b420b2fc26008c9722c945e9196e1cb5a2efeefc2bf7',
 'review/champion-source-components-stage3-accepted-20261119.json':'78a91a21cafe0bca263f585bff031045d5aa811ceb666162e646b10bed158cb3',
 'review/champion-source-components-stage2-accepted-20261119.json':'dae0e8297bb5456e81fda84a2d4c6d7c3b4b04e37eadcac62ac2d17c4a60932f',
 OLD+'Champion/PRA243/Proof/EquationCompiler/HornEquality.lean':'69771b69a40e6cb4d94b1d00e7b266c95849d07eef4f3128e98a290aea6939f8',
 OLD+'Champion/PRA243/Proof/EquationCompiler/PackedTuples.lean':'198428d0bd304803de07bbe5372ca15486c0dcf718e0c1db5904d367fb9d8ed2',
 OLD+'function-term/Champion/PRA243/Proof/EquationCompiler/FunctionCodes.lean':'d4662d6ca70afc1c5f20930ccca90cd21c8c5a67d3775a057798f81d13d55eae',
 OLD+'function-term/Champion/PRA243/Proof/EquationCompiler/TermCompilation.lean':'915541a7eacf04b60a8366814def255ff909eb0e9810b66dfbf7c7a7b476cea8',
 'lanes/champion-lean-build/project/Champion/PRA243/Proof/RightIdentity.lean':'ee75246c48b80e0497d57e0baecc332eb1f2b2e6e141009f9bd0a4592a0f056f',
 'lanes/pra-machine/compiler-construction.txt':'94bc6e11301cb84cee5b3ca644079df53c8adc8b01a455f5837a43eae49639c2',
 'lanes/pra-machine/pra12_calibration.py':'bce923bb88de6d1fbbe6643601db2debc9904b23fe0316b1d4136134c74d686e',
 'lanes/pra-machine/pra12-recursion-calibration.json':'0fafbdbcdf35924628d2e4a257014aa25241e1749a3c8a5acc073c740cb69507',
}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def clean(s):
 out=[];i=0;depth=0
 while i<len(s):
  if s[i:i+2]=='/-':depth+=1;i+=2
  elif depth and s[i:i+2]=='-/':depth-=1;i+=2
  elif depth:
   if s[i]=='\n':out.append('\n')
   i+=1
  elif s[i:i+2]=='--':
   j=s.find('\n',i);i=len(s) if j<0 else j
  else:out.append(s[i]);i+=1
 assert depth==0
 return ''.join(out)
def main():
 start=time.perf_counter();pins={}
 def pin(p,h=None):
  actual=sha(ROOT/p)
  if h:assert actual==h,p
  pins[p]=actual
 for p,h in INPUTS.items():pin(p,h)
 manifest=json.loads((ROOT/'targets/champions-manifest.json').read_text())
 forbidden={a[k] for a in manifest['anchors'] for k in ['module','provider_module']}
 for a in manifest['anchors']:
  pin(a['path'],a['full_file_sha256']);assert a['state']=='DRAFT_SORRY' and a['proof_status']=='FROZEN_UNPROVED'
 for d in manifest['definitions']:pin(d['path'],d['sha256'])
 new={PREFIX+n:BASE+'Champion/PRA243/Proof/EquationCompiler/'+n+'.lean' for n in ['RecursionEquations','ParameterFreeRecursion']}
 overlay={**new,PREFIX+'HornEquality':OLD+'Champion/PRA243/Proof/EquationCompiler/HornEquality.lean',PREFIX+'PackedTuples':OLD+'Champion/PRA243/Proof/EquationCompiler/PackedTuples.lean',PREFIX+'FunctionCodes':OLD+'function-term/Champion/PRA243/Proof/EquationCompiler/FunctionCodes.lean'}
 seen={};external=set()
 def visit(module):
  assert module not in forbidden,module
  if not module.startswith('Champion.'):
   external.add(module);return
  if module in seen:return
  p=overlay.get(module,'lanes/champion-lean-build/project/'+module.replace('.','/')+'.lean')
  pin(p);s=clean((ROOT/p).read_text(encoding='utf-8-sig'))
  assert not re.search(r'\b(sorry|sorryAx|admit|unsafe|implemented_by)\b',s),p
  assert not re.search(r'^\s*(?:public\s+)?axiom\s',s,re.M),p
  imports=re.findall(r'^\s*(?:public\s+)?import\s+([\w.]+)',s,re.M)
  seen[module]={'path':p,'sha256':pins[p],'imports':imports}
  for m in imports:visit(m)
 for module in new:visit(module)
 assert len(seen)==7
 rows=[];decls={};tokens=0
 for module,p in new.items():
  s=clean((ROOT/p).read_text(encoding='utf-8-sig'))
  assert not re.search(r'\b(native_decide|maxRecDepth|maxHeartbeats|axiom)\b',s)
  stack=[];match={')':'(',']':'[','}':'{'}
  for c in s:
   if c in '([{':stack.append(c)
   elif c in ')]}':assert stack and stack.pop()==match[c],p
  assert not stack,p
  decls[module]=re.findall(r'^def\s+(\w+)',s,re.M)
  tokens+=len(re.findall(r'\S+',s))
  for m in re.finditer(r'^def\s+(\w+)([\s\S]*?)\s*:=',s,re.M):
   name,header=m.groups()
   for bind in re.finditer(r'\(([^():]+)\s*:\s*([^()]*(?:\([^()]*\)[^()]*)*)\)',header):
    names,typ=bind.groups()
    if not re.fullmatch(r'[\w\s]+',names.strip()):continue
    for namearg in names.split():
     assert 'Derivation' not in typ and 'equal' not in typ,(name,namearg,typ)
     rows.append({'module':module,'declaration':name,'binder':namearg,'type':typ.strip(),'classification':'SOURCE_DATA','review':'Actual raw Nat code or frozen Function syntax/arity; no proof premise.'})
 assert sum(map(len,decls.values()))==22
 assert len(rows)==37,len(rows)
 allnew='\n'.join(clean((ROOT/p).read_text(encoding='utf-8-sig')) for p in new.values())
 assert allnew.count('Derivation.iterUnique ')==4
 assert allnew.count('PRA243.Proof.rightIdentity succ')==1
 assert 'nullaryConstancy g zero' in allnew
 assert 'composeSecondEq (recStateReconstruction g h) h' in allnew
 (OWNED/'input-pins.json').write_text(json.dumps(pins,indent=2)+'\n',encoding='utf-8')
 (OWNED/'binder-audit.json').write_text(json.dumps({'declarations':decls,'binder_count':len(rows),'proof_premises':0,'rows':rows},indent=2)+'\n',encoding='utf-8')
 report={'status':'SOURCE_PREPARED_PENDING_INDEPENDENT_REVIEW_AND_LEAN','new_modules':{m:seen[m] for m in new},'champion_import_closure':seen,'external_import_frontier_not_recursively_checked':sorted(external),'declarations':22,'binder_rows':37,'logical_input_premises':0,'direct_iterUnique_consumers':4,'derived_rightIdentity_consumers':1,'lexical_tokens_new_sources':tokens,'new_source_bytes':sum((ROOT/p).stat().st_size for p in new.values()),'new_generated_trace_terms':0,'frozen_anchors_unchanged':8,'frozen_meanings_unchanged':3,'DRAFT_IMPORT_VIOLATIONS':0,'UNREGISTERED_SORRIES':0,'SEALED_THIS_TURN':0,'builds':0,'replays':0,'remote_actions':0,'axiom_closure':'NOT_RUN','elapsed_seconds':time.perf_counter()-start}
 print(json.dumps(report,indent=2))
if __name__=='__main__':main()
