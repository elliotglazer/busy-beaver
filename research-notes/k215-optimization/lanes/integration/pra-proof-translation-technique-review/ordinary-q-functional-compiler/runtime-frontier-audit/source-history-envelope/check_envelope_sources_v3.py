"""Read-only source and symbolic-bound checks; never runs the source program.
Run with --record once to save a receipt; later runs compare all stable fields.
This checker is not a proof assistant and does not certify the source theorem.
"""
from pathlib import Path
import hashlib,json,time,sys
ROOT=Path(__file__).resolve().parents[6]
OUT=Path(__file__).resolve().parent
Q='lanes/q-machine/viable-alternative/'
M='lanes/bb196-lean-build/pa196/M6/Source/'
I='lanes/integration/'
P=I+'pra-proof-translation-technique-review/'
F=P+'ordinary-q-functional-compiler/runtime-frontier-audit/source-history-envelope/'
L='lanes/logical-basis/bb195-metatheory/'
EXPECTED={
 F+'guarded-source-history-envelope-v3.txt':'c204a169f538fa90969eadd18ba97a3b76c7a9123befe4fca165151eff4a9074',
 Q+'q218-bounded-persistent-enumeration.txt':'9a84d27d985f30ba030b8b57de47a54c810103c4d941f74e5b770036b0e31af3',
 Q+'q218-bounded-command-word-construction.txt':'531c03138095545e2e02564af7d0d2d236b6edf211c446a3b25ac967521df990',
 Q+'q218-bounded-word-execution.txt':'72152fe5112be5b6d47cbcf3bc2606978bd231d5d56ff1530ef9feb288350881',
 I+'pra-ordinary-q-functional-independent-review/native-soundness-metatheory/source-enumerator/site50-persistent-enumerator-v2.txt':'4a2d2c0dcf64b5ee62d71351f4577f0385be7dc5b772e40c6a7754c2a52776f2',
 P+'ordinary-q-fixed-suppliers/native-to-q-audit/source-command-execution/source-command-execution-proof-v1.txt':'8255dbadd481c8bafc21ccc3682b5d0e5eadea59d21c871422de7c4c2a22d7e2',
 Q+'q-full218/source.sites.json':'70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd',
 M+'Syntax.lean':'92e8a61c3e8af4f4fff888254134ed795c28649d839f6fd8b9088c664b0e547f',
 M+'Semantics.lean':'8a3b455bd44831ce4f593dd32345dd53b17b8471bac13631b259e637faa88ce2',
 'lanes/bb196-lean-build/pa196/vendor/Foundation/Foundation/FirstOrder/Arithmetic/Exponential/Exp.lean':'15be91e6592911e9225c3b28086a99475881b57638da51506d651df32bce4263',
 L+'bounded-scan-existence-from-omega1.txt':'23b439c95be1ce06e9a3d0fe41af0e67d40e13758c8e6705901f3ce504165c79',
 L+'packed-native-proof-delta0.txt':'efefdfc15af708b96571ddbfdeebd25156898b135125bd2efb17aae2f5180b98',
 L+'finite-family-and-cut-obstructions.txt':'00c6625e81472d6d88b96c56bfb7573a13a1680897f56573f9dd458769ca1e97',
}

def check():
 start=time.perf_counter();pins={};sources={}
 for path,pin in EXPECTED.items():
  raw=(ROOT/path).read_bytes();assert len(raw)<3*1024*1024
  digest=hashlib.sha256(raw).hexdigest();assert digest==pin,(path,digest)
  pins[path]={'sha256':digest,'bytes':len(raw)};sources[path]=raw.decode('utf-8-sig')
  if path.endswith('/Exponential/Exp.lean'):
   normalized=hashlib.sha256(raw.replace(b'\r\n',b'\n')).hexdigest()
   assert normalized=='16b0e560464126d33d6a140fa2853c27834e281885e4b5bb97db1f42528a6082'
   pins[path]['lf_normalized_sha256']=normalized
 sites=json.loads(sources[Q+'q-full218/source.sites.json'])
 assert len(sites)==4702
 trie={}
 for i,(path,op,arg) in enumerate(sites):
  assert path and set(path)<={'0','1'} and op in ('CI','CD','CB','CC','CH')
  if op in ('CI','CD'):assert 0<=arg<9
  if op in ('CB','CC'):assert isinstance(arg,int) and arg>=0
  if op=='CH':assert arg is None
  node=trie
  for b in path:
   assert 'i' not in node;node=node.setdefault(b,{})
  assert not node;node['i']=i
 def locate(path):
  node=trie
  for j,b in enumerate(path):
   if 'i' in node:
    assert set(path[j:])<={'0'};return node['i']
   node=node[b]
  while 'i' not in node:node=node['0']
  return node['i']
 def after(path):
  k=path.rfind('0')
  return None if k<0 else locate(path[:k]+'1'+'0'*(len(path)-k-1))
 def cut(path,bit,count):
  pos=len(path)
  for _ in range(count):
   pos=path.rfind(bit,0,pos);assert pos>=0
  return path[:pos]
 table=[]
 for path,op,a in sites:
  if op=='CI':row=['inc',a,after(path)]
  elif op=='CD':row=['dec',a,after(cut(path,'0',1)),after(path)]
  elif op=='CB':row=['jump',after(cut(path,'0',a))]
  elif op=='CC':row=['jump',locate(cut(path,'1',a))]
  else:row=['halt']
  offset={'inc':2,'dec':2,'jump':1,'halt':1}[row[0]]
  assert all(t is None or 0<=t<4702 for t in row[offset:])
  table.append(row)
 assert [i for i,row in enumerate(table) if row==['halt']]==[10]
 assert sites[50]==['1010100100000','CD',1]
 assert table[48]==['dec',3,4690,49] and table[49]==['dec',3,4583,50]
 assert table[4689]==['jump',25] and table[4701]==['jump',0]
 assert table[0]==['dec',5,4,1] and table[4]==['dec',6,10,5]
 # Arithmetic control tags: halted/exited/malformed are distinct from EVERY at.
 assert [0,1,2]+[i+3 for i in range(4702)]==list(range(4705))
 assert 50+3==53 and 4702+3==4705

 # Only small coefficient/exponent comparisons; no input tower or C is formed.
 assert 4*4702==18808
 assert 800<=2**13 and 4702<2**13 and 2700<=2**12
 assert 5+14<2**(18816-18808) # stronger than 5*2^18808+14 < 2^18816
 p0=256
 assert p0**3>=18817
 assert p0**4>=3*p0**3+1 and p0**4>=2*p0**3+1
 assert 2**6>3*3+7
 # Successor step of 2^(2z)>3z+7 has positive difference9z+18.
 assert 4*3-3==9 and 4*7-(3+7)==18
 assert 96<128 and 2**7==128
 assert 2**32>32**4
 # For z>=32, z^4-4z^3-6z^2-4z-1>0 follows by monotone factors.
 assert 32**4-4*32**3-6*32**2-4*32-1>0
 # 2+10(H+1)<=12(H+1), H>=0, difference 2H.
 assert 12-10==2 and 12-(2+10)==0
 # 12(H+1)<=24H for H>=1; 24<32 is strict slack.
 assert 24-12==12 and 24<32

 result={
  'scope':'Pin, complete raw-trie resolution and symbolic coefficient checks only; conventional guarded proof requires independent source review.',
  'pins':pins,
  'source_binding':{'sites':len(table),'resolved_table_sha256':hashlib.sha256(json.dumps(table,separators=(',',':')).encode()).hexdigest(),'halt_site':10,'initial_site':50,'initial_logical_registers':[4,0,0,0,0,0,0,0,0],'auxiliary_initial_control':53,'source_register_count':9,'record_fields':10,'header_fields':2,'terminal_control_tags':{'halted':0,'exited':1,'malformed':2},'at_control':'ordinal+3'},
  'symbolic_bound_parameters':{'f':'100*(B+1)^3','fixed_iterations':4702,'fixed_degree':'2^18808','C':'2^18816','p':'c+v+256','K':'(c+1)^2','V':'2^(p^3)','R':'2^V','H':'2^(V^2)','field_width':'V^3','radix':'2^(V^3)','position_exponent_cap':'12*V^3*(H+1)','internal_Exp_cap':'fourth power of position cap; 4e_star<W','supplied_guard_internal_cap':'literal fourth power of guard output; no self-bound asserted','local_guard':'E3(p^4)','native_guard':'E6((n+w+v3+256)^8)','v3':'2^130+1'},
  'execution_scope':{'source_instructions_executed':0,'TM_steps_executed':0,'expanded_towers':0,'Lean_builds':0,'producer_helper_imports':0},
  'seconds':time.perf_counter()-start,
 }
 out=OUT/'source-envelope-check-v3.json'
 if out.exists():
  saved=json.loads(out.read_text(encoding='utf-8'));saved.pop('seconds')
  stable=dict(result);stable.pop('seconds');assert saved==stable
 elif '--record' in sys.argv:
  with out.open('x',encoding='utf-8',newline='\n') as stream:json.dump(result,stream,indent=2);stream.write('\n')
 else:raise SystemExit('Missing saved receipt: use --record only in the assigned writable lane.')
 print(json.dumps({'pass':True,'seconds':result['seconds'],'receipt_sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'resolved_table_sha256':result['source_binding']['resolved_table_sha256']}))
if __name__=='__main__':check()
