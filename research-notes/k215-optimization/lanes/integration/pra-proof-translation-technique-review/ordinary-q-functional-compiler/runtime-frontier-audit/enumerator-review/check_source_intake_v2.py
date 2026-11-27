"""Independent source resolver and finite syntax checks; no program/trace execution."""
import json,hashlib,time,re
from pathlib import Path
ROOT=Path(__file__).resolve().parents[6]
OUT=Path(__file__).resolve().parent

def check():
 t=time.perf_counter();pins={}
 def read(path):
  raw=(ROOT/path).read_bytes();assert len(raw)<3*1024*1024
  pins[path]=hashlib.sha256(raw).hexdigest();return raw.decode('utf-8-sig')
 q='lanes/q-machine/viable-alternative/'
 m='lanes/bb196-lean-build/pa196/M6/Source/'
 sites=json.loads(read(q+'q-full218/source.sites.json'))
 assert pins[q+'q-full218/source.sites.json']=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 program_path='lanes/champion-lean-build/project/Q218/Program.lean'
 program=read(program_path);assert pins[program_path]=='1157bf1604ef8d07ce2ae3156a2afe7617b4af84e235444c79bcbe2a34b0a58b'
 definitions={}
 for line in program.splitlines():
  if not line.startswith('def node'):continue
  left,rhs=line.split(' := ');name=left.split()[1]
  tokens=re.findall(r'node[0-9]+|\.[A-Za-z]+|[0-9]+|[()]',rhs)
  assert ''.join(tokens)==''.join(rhs.split())
  at=[0]
  def pop():
   token=tokens[at[0]];at[0]+=1;return token
  def term():
   token=pop()
   if token=='(':
    ans=term();assert pop()==')';return ans
   if token=='.node':return ('branch',term(),term())
   if token=='.leaf':
    assert pop()=='(';op=pop();arg=None if op=='.halt' else int(pop());assert pop()==')'
    return ('op',op,arg)
   assert token in definitions;return definitions[token]
  value=term();assert at[0]==len(tokens);definitions[name]=value
 assert len(definitions)==176 and 'def trie : Tree := node175' in program
 generated=[];pending=[('',definitions['node175'])]
 mapping={'.inc':'CI','.dec':'CD','.breakTo':'CB','.continueTo':'CC','.halt':'CH'}
 while pending:
  path,node=pending.pop()
  if node[0]=='op':generated.append([path,mapping[node[1]],node[2]])
  else:pending.extend([(path+'1',node[2]),(path+'0',node[1])])
 assert generated==sites and len(sites)==4702

 for f in ['Syntax.lean','Semantics.lean','Enumeration.lean','FetchUnpairBinding.lean','FetchUnpairTransport.lean']:read(m+f)
 for f in ['q218-bounded-persistent-enumeration.txt','q218-bounded-command-word-construction.txt','q218-bounded-word-execution.txt','q218-uniform-selector-correctness.txt']:read(q+f)
 tree={}
 for i,(path,op,r) in enumerate(sites):
  assert op in ['CI','CD','CB','CC','CH']
  if op in ['CI','CD']:assert 0<=r<9
  n=tree
  for bit in path:
   assert 'ordinal' not in n
   n=n.setdefault(bit,{})
  assert not n;n['ordinal']=i
 def locate(path):
  n=tree
  for j,bit in enumerate(path):
   if 'ordinal' in n:
    assert set(path[j:])<={'0'};return n['ordinal']
   n=n[bit]
  while 'ordinal' not in n:n=n['0']
  return n['ordinal']
 def after(path):
  k=path.rfind('0')
  return None if k<0 else locate(path[:k]+'1'+'0'*(len(path)-k-1))
 def cut(path,bit,k):
  j=len(path)
  for _ in range(k):j=path.rfind(bit,0,j);assert j>=0
  return path[:j]
 def resolve(i):
  path,op,r=sites[i]
  if op=='CI':return ['inc',r,after(path)]
  if op=='CD':return ['dec',r,after(cut(path,'0',1)),after(path)]
  if op=='CB':return ['jump',after(cut(path,'0',r))]
  if op=='CC':return ['jump',locate(cut(path,'1',r))]
  return ['halt']
 fetch=[['dec',8,27,26],['jump',34],['dec',0,31,28],['inc',8,29],['inc',6,30],['jump',27],['inc',0,32],['dec',6,34,33],['jump',31]]
 assert [resolve(i) for i in range(25,34)]==fetch
 # Literal rebase of retained14-row FetchUnpair expected block, including exit.
 old=[['dec',8,17,10],['inc',7,11],['dec',6,13,12],['jump',16],['dec',7,16,14],['inc',6,15],['jump',13],['jump',9],['dec',7,20,18],['inc',8,19],['jump',17],['dec',6,23,21],['inc',3,22],['jump',20]]
 shifted=[]
 for row in old:
  offset=1 if row[0]=='jump' else 2
  shifted.append(row[:offset]+[n+25 for n in row[offset:]])
 assert [resolve(i) for i in range(34,48)]==shifted
 assert resolve(48)==['dec',3,4690,49] and resolve(49)==['dec',3,4583,50]
 assert resolve(4689)==['jump',25] and resolve(4701)==['jump',0]
 assert resolve(0)==['dec',5,4,1] and resolve(4)==['dec',6,10,5] and resolve(10)==['halt']
 assert sites[50]==['1010100100000','CD',1]
 def pair(a,b):return (a+b)*(a+b+1)//2+b
 def encode(cmd,tail):
  if cmd[0]=='shift':return pair(0,tail)
  if cmd[0]=='mp':return pair(1,pair(cmd[1],tail))
  return pair(cmd[1]+2,pair(cmd[3],pair(cmd[2],tail)))
 # Fixed literals only; no trace/word execution. Candidate3 is singleton AX0.
 assert encode(['ax',0,0,0],0)==3
 def wordcode(word):
  k=0
  for cmd in reversed(word):k=encode(cmd,k)+1
  return k-1
 assert wordcode([['shift'],['shift']])==2
 assert wordcode([['ax',0,0,0]])==3
 min3=wordcode([['ax',0,0,0],['shift'],['shift']]);assert min3>=4
 selected={str(i):resolve(i) for i in list(range(0,51))+list(range(4689,4702))}
 result={'scope':'Independent raw-source control reconstruction only; no source/TM execution or general theorem checked by samples','pins':pins,'selected_edges':selected,'fetch_decode_rebase':{'from':[9,23],'to':[34,48],'shift':25,'full_frame_registers_preserved':['N','T','W','D','H']},'candidate2':['SHIFT','SHIFT'],'candidate3':['AX(0,0,0)'],'startup':{'site':50,'N':4,'other_registers':0},'minimal_AX_then_two_commands_code':min3,'no_additional_source_registers':True,'seconds':time.perf_counter()-t}
 raw=(json.dumps(result,indent=2)+'\n').encode();dest=OUT/'source-intake-v2.json'
 if dest.exists():
  old=json.loads(dest.read_text());old.pop('seconds');new=dict(result);new.pop('seconds');assert old==new
 else:dest.write_bytes(raw)
 print(json.dumps({'pass':True,'seconds':result['seconds'],'source_intake_sha256':hashlib.sha256(dest.read_bytes()).hexdigest()}))
if __name__=='__main__':check()
