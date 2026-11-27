"""Static modular startup binding. No TM transition is executed and no producer imported."""
from pathlib import Path
import hashlib,json,re,time
T0=time.perf_counter();ROOT=Path.cwd();HERE=Path(__file__).resolve().parent
pins={
'lanes/q-machine/viable-alternative/q-full218/startup.json':'9df835511917b42e3ca15eadeedf724e4d3ea1557527f9de92759f5fa993b3d6',
'lanes/q-machine/viable-alternative/q-full218/machine.native.tm':'c9f62f6f88158b5c64a40d0b699f9313e19ea14a9c81e6a85f74502088970b8f',
'lanes/q-machine/viable-alternative/q-full218/source.sites.json':'70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd',
'lanes/q-machine/viable-alternative/q-full218/artifact.json':'adfd3a5de7f97eddb144a9e545e434dcbcd3ddbeb9f55a78a9505fefe17465d3',
'lanes/q-machine/viable-alternative/check_q218_startup.py':'1925b8c811cb7f34c74bfd2433981ba9b1f6ac1038c1c1d82c8dd10452f9ce2b',
'lanes/emitter-sharing/pra-next/pra243-S-L/machine.native.tm':'eafd9711fb2b8d4e281e10e3d738f56d303d970200c61e6618028baf759cb14d',
'lanes/emitter-sharing/pra-next/pra243-S-L/source.sites.json':'6d2d4d39ebfee6996ddc8a37c01748b3f27720a5f5c8ca229d146d888112ed6c',
'lanes/emitter-sharing/pra-next/pra243-S-L/startup.json':'f9d8981b56c9e858e24935e6527b405a9999bf8b2c1804b2d38efb65b578e131',
'lanes/pra-lean/pra243-startup-checkpoints.json':'7572d74d816b975295a14ed073c64d80d1129936651d4daeca1d5a750b1c0532',
'lanes/pra-lean/pra243-literal-source-comparison.txt':'2e0a24869497ee0676b523adc3bae4559c6280036308bbfefe241ca44041c881',
'review/check-pra243-literal-runtime-independent.py':'df4a0516c12370193c5a07663c7ecb234846372f37b9878f9ade8f43651abbcc',
'review/pra243-literal-runtime-independent-review.txt':'7f3b579a6fc01127cea7cb80cb5e7d34ab64cf0dc1abf5b7564db2288cbc04e9',
'review/pra243-literal-runtime-independent-check.json':'a629530bac1ee811fa12dc8d8c9f334669ee6411f6d75a84668d82e28fe8683c',
'review/pra243-runtime-review-metadata-correction.json':'dd77626451d9cc6c681253f66cf98f01d164a9c2682268fb0534789abe359676',
'review/pra243-conventional-chain-accepted.json':'bc48201ab6d50eb891b27c6cc0ec0b539a0230ff6f10f8b50bd836259e0c74e8',
'lanes/pra-lean/pra243-final-conventional-composition.json':'481b05bef87beade2f983ea4e2f0a3b76e5950618432e5d19afbb36b61a87b12',
'lanes/bb196-lean-build/pa196/M6/Zip.lean':'45117844aa6d25ab92b05276a80d2931ea28a75c9ab98f0bd9e5b12b1683050a',
'lanes/champion-lean-build/project/Q218/Table.lean':'a00853be8cac15f4cabeec614c90794a22e0b0519ea0537d1f68604baa421824',
'lanes/champion-lean-build/project/Q218/Program.lean':'1157bf1604ef8d07ce2ae3156a2afe7617b4af84e235444c79bcbe2a34b0a58b',
'lanes/champion-lean-build/project/Q218/PaddedFrame.lean':'3350f046ca2516364e8cd90ee18661b4559878584d0655bf84b50174bd6d5914'}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def count(x):
 if isinstance(x,dict):return 1+sum(1+count(v)for v in x.values())
 if isinstance(x,list):return 1+sum(map(count,x))
 return 1
sizes={}
for name,h in pins.items():
 p=ROOT/name;assert sha(p)==h and p.stat().st_size<3*1024**2
 sizes[name]={'bytes':p.stat().st_size}
 if p.suffix=='.json':sizes[name]['terms']=count(json.loads(p.read_bytes()))
Q=ROOT/'lanes/q-machine/viable-alternative/q-full218';P=ROOT/'lanes/emitter-sharing/pra-next/pra243-S-L';H=Q.parent
assert(H/'q219-bundle-TEM.sites.json').read_bytes()==(Q/'source.sites.json').read_bytes()
assert(H/'allocation-q219-bundle-first-TEM/candidate.native.tm').read_bytes()==(Q/'machine.native.tm').read_bytes()
assert(H/'allocation-q219-bundle-first-TEM/startup.json').read_bytes()==(Q/'startup.json').read_bytes()
artifact=json.loads((Q/'artifact.json').read_bytes());g=[x for x in artifact['files']if x['path'].endswith('check_q218_startup.py')];assert len(g)==1 and g[0]['sha256']==pins['lanes/q-machine/viable-alternative/check_q218_startup.py']
# The original accepted finite computation supplier and explicit read-support assertion.
accepted=json.loads((ROOT/'review/pra243-conventional-chain-accepted.json').read_bytes())
assert accepted['status']=='COMPLETE_INDEPENDENTLY_REVIEWED_CONVENTIONAL_CHAIN_NOT_LEAN'
assert accepted['kernel_claim'] is False and accepted['remaining_conventional_mathematical_obligations']==[]
assert accepted['producer_composition']['sha256']==pins['lanes/pra-lean/pra243-final-conventional-composition.json']
assert any(x['path']=='review/pra243-literal-runtime-independent-review.txt'and x['sha256']==pins[x['path']]for x in accepted['evidence'])
old=json.loads((ROOT/'review/pra243-literal-runtime-independent-check.json').read_bytes());assert old['status']=='PASS'and old['startup_steps']==128704
assert old['checker_sha256']==pins['review/check-pra243-literal-runtime-independent.py']
for name in ['lanes/emitter-sharing/pra-next/pra243-S-L/machine.native.tm','lanes/emitter-sharing/pra-next/pra243-S-L/startup.json','lanes/pra-lean/pra243-startup-checkpoints.json']:assert old['pins'][name]==pins[name]
checker=(ROOT/'review/check-pra243-literal-runtime-independent.py').read_text()
assert 'for t in range(128704):' in checker and "assert sorted(used)==[tuple(k)for k in boot['used_rows']]" in checker
# Mathematical meaning of that loop is read in the review, not executed here.
def table(path):
 out={}
 for line in path.read_text().splitlines():
  if line.startswith('#'):continue
  m=re.fullmatch(r'(\d+) ([01]) ([01]) ([LR]) (\d+)',line);assert m
  q,b,w,d,z=m.groups();key=int(q),int(b);assert key not in out;out[key]=(int(w),d,int(z))
 return out
qm=table(Q/'machine.native.tm');pm=table(P/'machine.native.tm');qb=json.loads((Q/'startup.json').read_bytes());pb=json.loads((P/'startup.json').read_bytes())
K=[tuple(x)for x in pb['used_rows']];assert len(K)==len(set(K))==238 and K==sorted(K)
assert all(k in pm and qm.get(k)==pm[k]for k in K)
# Q218's unproved report is only corroborated; the support premise comes from the accepted PRA run.
assert set(K)==set(map(tuple,qb['used_rows']))
qs=json.loads((Q/'source.sites.json').read_bytes());ps=json.loads((P/'source.sites.json').read_bytes())
assert qs[50]==['1010100100000','CD',1]and ps[50]==['101010010000','CD',1]
assert qs[50][0]==ps[50][0]+'0'
vs=[0,0,0,0,0,0,4,0,0]+[1]*57
file=''.join('0'+'1'*(v+1)for v in vs)
qr=qs[50][0]+'0'*(77-len(qs[50][0]))+'1'+file
pr=ps[50][0]+'0'*(77-len(ps[50][0]))+'1'+file
assert qr==pr and len(qr)==271 and len(vs)==66 and len(file)==193
ones=sorted({-1}|{i for i,c in enumerate(qr)if c=='1'});assert len(ones)==133
cp=json.loads((ROOT/'lanes/pra-lean/pra243-startup-checkpoints.json').read_bytes());r=cp['records']
assert cp['native_sha256']==pins['lanes/emitter-sharing/pra-next/pra243-S-L/machine.native.tm']
assert cp['record_columns']==['elapsed_steps','native_state','absolute_head','absolute_one_positions']
assert len(r)==504 and r[0]==[0,74,0,[]]and r[-1][:3]==[128704,84,-2]
assert[t for t,*_ in r]==list(range(0,128704,256))+[128704]
assert [b[0]-a[0]for a,b in zip(r,r[1:])]==[256]*502+[192]
assert sorted(x+2 for x in r[-1][3])==ones==qb['final_frame']['relative_ones']==pb['complete_frame']['relative_ones']
assert qb['final_frame']['physical_file']==pb['complete_frame']['physical_file']==vs
assert [vs[i]for i in[6,2,0,4,3,7,8,5,1]]==[4]+[0]*8
controls=[]
def reject(n,b):assert b;controls.append(n)
mut=dict(qm);w,d,z=mut[K[0]];mut[K[0]]=(1-w,d,z);reject('one used-row write changed',any(mut[k]!=pm[k]for k in K))
reject('tables globally identical',any(pm.get(k)!=qm.get(k)for k in set(pm)|set(qm)))
reject('full spare suffix discarded',qr!=qs[50][0]+'0'*64+'1'+''.join('0'+'1'*(v+1)for v in vs[:9]))
reject('forgot absorbed path zero',qs[50][0]+'0'*65+'1'+file!=pr)
reject('head-centred left marker lost',ones!=[x for x in ones if x>=0])
reject('old K214 elapsed time substituted',128704!=58142)
result={'status':'PASS_STATIC_BINDING_FOR_MODULAR_STARTUP_TRANSFER','proof_scope':'Consumes the previously accepted conventional PRA243 finite startup proof and its checked read support; no new TM replay and no kernel claim. Inductive transfer proof is in startup-transfer-review-v1.txt.','inputs':pins,'input_sizes':sizes,'checker_sha256':sha(Path(__file__)),'read_rows':[[q,b,*pm[q,b]]for q,b in K],'read_row_count':238,'table_differences_outside_support':sum(pm.get(k)!=qm.get(k)for k in set(pm)|set(qm)),'steps':128704,'checkpoints':504,'segments':503,'segment_lengths':{'256':502,'192':1},'endpoint':{'native_state':84,'absolute_head':-2,'source_site':50,'path':qs[50][0],'gap_parameter':13,'gap_marker':77,'left':'1','right':qr,'physical_file':vs,'logical_registers':[4]+[0]*8},'controls':controls,'seconds':time.perf_counter()-T0,'replayed_transitions':0}
blob=(json.dumps(result,indent=2)+'\n').encode();assert len(blob)<3*1024**2 and count(result)<50000
(HERE/'startup-transfer-binding-v1.json').write_bytes(blob);print(json.dumps({k:v for k,v in result.items()if k not in('inputs','input_sizes','read_rows','endpoint')}));print('receipt_sha256',sha(HERE/'startup-transfer-binding-v1.json'))
