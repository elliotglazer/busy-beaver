from pathlib import Path
import copy,hashlib,json,re,time,datetime
ROOT=Path(r'C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization')
HERE=ROOT/'lanes/pra-lean'
START=time.monotonic()
LIMIT=3*1024*1024
def tick():
    assert time.monotonic()-START<24,'24-second review bound'
def read(path):
    tick()
    p=ROOT/path
    assert p.stat().st_size<=LIMIT,('oversized input',path)
    data=p.read_bytes()
    tick()
    return data
def sha(data): return hashlib.sha256(data).hexdigest()
certpath='lanes/k214-lean/Runtime/startup-checkpoints.json'
manpath='lanes/k214-lean/Runtime/startup-trace-manifest.json'
cb=read(certpath); mb=read(manpath)
assert sha(cb)=='3fa8ab0521a1c8f9be2fbfdb933814eb75c0d3912bf80c883d2af752f2a8ce2f'
assert sha(mb)=='bed923113302de0e7991f74ec79b45917cd66c1761949590f2bcf05902d63cd1'
cert=json.loads(cb); manifest=json.loads(mb)
for row in manifest['inputs']+manifest['outputs']:
    assert sha(read(row['path']))==row['sha256'],row['path']
def table(data):
    ans={}; initial=None
    for line in data.decode().splitlines():
        if line.startswith('#! start '):
            initial=int(line[9:]); continue
        if not line.strip() or line.startswith('#'): continue
        f=line.split()
        assert len(f)==5 and f[1] in ['0','1'] and f[2] in ['0','1'] and f[3] in ['L','R']
        q,b,w,d,t=f; key=(int(q),int(b))
        assert key not in ans
        ans[key]=(int(w),1 if d=='R' else -1,int(t))
    return initial,ans
nativeStart,native=table(read(cert['table']))
denseStart,dense=table(read('lanes/integration/k-safe-negative214/machine.tm'))
integ=json.loads(read('lanes/integration/k-safe-negative214/manifest.json'))
labels={int(k):v for k,v in integ['native_to_dense'].items()}
assert nativeStart==74 and denseStart is None and integ['start_state']==0 and labels[74]==0 and labels[84]==75
assert len(labels)==215 and set(labels.values())==set(range(215))
assert len(native)==len(dense)==428
for (q,b),(w,d,t) in native.items():
    assert dense[(labels[q],b)]==(w,d,labels[t])
assert 254 not in {q for q,b in native} and labels[254]==214

# Bind the literal Lean data independently, without loading either producer.
ntext=read('lanes/k214-lean/Runtime/NativeTable.lean').decode('utf-8')
nrows={}
pat=r'^\s*\| (\d+), b => if b then some \((true|false), (true|false), (\d+)\) else some \((true|false), (true|false), (\d+)\)$'
for line in ntext.splitlines():
    m=re.fullmatch(pat,line)
    if not m: continue
    q,w1,d1,t1,w0,d0,t0=m.groups()
    nrows[(int(q),1)]=(int(w1=='true'),1 if d1=='true' else -1,int(t1))
    nrows[(int(q),0)]=(int(w0=='true'),1 if d0=='true' else -1,int(t0))
assert nrows==native
assert '| _, _ => none' in ntext and 'M6.Zip.zc 74 [] []' in ntext
labblock=ntext.split('def nativeLabels : Array Nat := #[',1)[1].split(']',1)[0]
nlabels=list(map(int,re.findall(r'\d+',labblock)))
assert len(nlabels)==215 and all(labels[q]==d for d,q in enumerate(nlabels))
meaningpath='lanes/champion-lean-build/project/Champion/K214/Meaning.lean'
meaning=read(meaningpath)
assert sha(meaning)=='587857d18aac43823429ea6e69f7b4b6c807c5f7e2b45b6f1d2f009d0a679f56'
mt=meaning.decode('utf-8')
block=mt.split('def rows : Array (Bool × Bool × Nat) := #[',1)[1].split(']',1)[0]
rowlist=re.findall(r'\((true|false), (true|false), (\d+)\)',block)
assert len(rowlist)==428
mdense={(i//2,i%2):(int(w=='true'),1 if d=='true' else -1,int(q)) for i,(w,d,q) in enumerate(rowlist)}
assert mdense==dense
assert 'rows[q * 2 + (if read then 1 else 0)]?' in mt and 'M6.Zip.zc 0 [] []' in mt

def points(c):
    assert isinstance(c['head'],int)
    for key in ['l','r']:
        assert set(c[key])<=set('01')
        assert not c[key] or c[key][-1]=='1',('untrimmed',key)
    h=c['head']
    return {h-1-i for i,x in enumerate(c['l']) if x=='1'}|{h+i for i,x in enumerate(c['r']) if x=='1'}

def replay(checkpoints,rows):
    tick()
    assert len(checkpoints)==456
    first=checkpoints[0]
    assert first=={'step':0,'q':74,'dense_q':0,'head':0,'l':'','r':''}
    counts=[]; used=set(); first_hit=None
    final=checkpoints[-1]; targetones=points(final)
    for idx,(a,b) in enumerate(zip(checkpoints,checkpoints[1:])):
        tick()
        count=b['step']-a['step']
        assert count==(128 if idx<454 else 30),(idx,count)
        q=a['q']; h=a['head']; ones=points(a)
        assert labels[q]==a['dense_q']
        for k in range(count):
            readbit=int(h in ones); used.add((q,readbit))
            assert (q,readbit) in rows,('halt',idx,k)
            w,d,q=rows[(q,readbit)]
            if w: ones.add(h)
            else: ones.discard(h)
            h+=d
            if q==84 and h==-2 and ones==targetones and first_hit is None:
                first_hit=a['step']+k+1
        assert (q,h,ones)==(b['q'],b['head'],points(b)),('segment',idx)
        assert labels[q]==b['dense_q']
        counts.append(count)
    assert sum(counts)==58142 and first_hit==58142,(sum(counts),first_hit)
    return counts,used,first_hit

counts,used,hit=replay(cert['checkpoints'],native)
assert cert['steps']==58142 and cert['segment_count']==455 and cert['segment_bound']==128
assert cert['read_rows']==[list(x) for x in sorted(used)]
assert cert['first_target_step']==hit
last=cert['checkpoints'][-1]; target=cert['target']
assert last['q']==target['native_control']==84
assert last['dense_q']==target['dense_control']==75
assert last['head']==target['absolute_head']==-2
assert last['l']==target['l']=='1' and last['r']==target['r']
assert len(last['r'])==147 and len(points(last))==66

# Decode actual final tape independently, instead of trusting target metadata.
bits=last['r']; assert bits[:49]=='1'+'0'*47+'1'
pos=49; actual=[]
while pos<len(bits):
    assert bits[pos]=='0'; pos+=1
    begin=pos
    while pos<len(bits) and bits[pos]=='1': pos+=1
    assert pos>begin
    actual.append(pos-begin-1)
assert actual==[0,0,0,0,0,0,2,0,0]+[1]*26
assert actual==target['physical_file'] and len(actual)==35
assert bits=='1'+'0'*47+'1'+''.join('0'+'1'*(v+1) for v in actual)
perm=[6,2,0,4,3,7,8,5,1]
logical=[actual[i] for i in perm]
assert perm==target['physical_register_map']
assert logical==target['logical_registers']==[2,0,0,0,0,0,0,0,0]
source=json.loads(read('lanes/formula-encoding/pa196-backend/pa-round2-0-0-h5swap.json'))
assert source[25]==target['source_site']==['100000','CD',8]
assert target['source_control']=={'at':25}
assert target['physical_header_span']==48 and target['padding_after_path']==42
assert target['frame_parameter_n']==target['frame_extra']==0
assert bits==source[25][0]+'0'*42+'1'+''.join('0'+'1'*(v+1) for v in actual)

# Semantic negative controls are separate from the immutable input-hash checks.
negative=[]
def rejects(name,thunk):
    try: thunk()
    except (AssertionError,KeyError): negative.append(name)
    else: raise AssertionError(('negative control accepted',name))
bad=copy.deepcopy(cert['checkpoints']); bad[200]['r']=('1' if bad[200]['r'][0]=='0' else '0')+bad[200]['r'][1:]
rejects('interior checkpoint bit',lambda:replay(bad,native))
badhead=copy.deepcopy(cert['checkpoints']); badhead[-1]['head']+=1
rejects('final absolute head',lambda:replay(badhead,native))
wrong=dict(native); w,d,q=wrong[(74,0)]; wrong[(74,0)]=(1-w,d,q)
rejects('used transition write',lambda:replay(cert['checkpoints'],wrong))
assert ''.join('0'+'1'*(v+1) for v in actual[:-1])!=bits[49:]
negative.append('delete one spare register changes complete tape')
assert source[25][0]+'0'*41+'1'+bits[49:]!=bits
negative.append('one-cell header-gap change')
tick()
out={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'PASS_EXTERNAL_INDEPENDENT_REPLAY','subject_sha256':sha(cb),'manifest_sha256':sha(mb),'checker_sha256':sha(Path(__file__).read_bytes()),'frozen_meaning_sha256':sha(meaning),'exact_table_rows':428,'segments_checked':455,'steps_checked':58142,'step_bounds':{'normal_segment':128,'last':30},'read_rows':len(used),'first_exact_target_step':hit,'final_native_control':84,'final_dense_control':75,'final_absolute_head':-2,'final_left_bits':last['l'],'final_right_length':len(bits),'one_bits':len(points(last)),'source_ordinal':25,'source_path':'100000','source_instruction':['CD',8],'header_span':48,'header_padding':42,'physical_file':actual,'logical_registers':logical,'negative_controls':negative,'seconds':time.monotonic()-START,'local_lean':False,'kernel_claim':False}
raw=(json.dumps(out,indent=2)+'\n').encode()
assert len(raw)<LIMIT
dest=HERE/'k214-startup-independent-replay.json'; dest.write_bytes(raw)
print(json.dumps({'status':out['status'],'seconds':out['seconds'],'segments':455,'steps':58142,'output_sha256':sha(raw),'checker_sha256':out['checker_sha256'],'bytes':len(raw)}))
