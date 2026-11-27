"""Source-bound checks and corruptions for the concrete old-C3 support-alpha packet."""
from pathlib import Path
import ast,copy,hashlib,json,time
from datetime import datetime,timezone
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory';START=time.monotonic()
IP=H/'inspect_c3_old_p_alignment_v2.py';ih=hashlib.sha256(IP.read_bytes()).hexdigest();src=IP.read_text();assert src.count('\nreport=')==1
v={'__file__':str(IP)};exec(compile(src.split('\nreport=')[0],str(IP),'exec'),v)
CP='a187c2d611a8b781f6bf42b0be449b00c3047ddff265b3165cfa5f5688149e4a';PP='65bb0af135fd81aabc88e318e691d2bb9c319aadce5bc00eee4ce28f4828e23c'
def load(p,pin):r=p.read_bytes();assert len(r)<3*2**20 and hashlib.sha256(r).hexdigest()==pin;return json.loads(r)
C=load(H/'native-c3-old-p-support-alpha-certificate.json',CP);P=load(H/'native-neighborhood-probe-change-certificate.json',PP)
reader=M/'check-native-library-q218.py';RP='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750';assert hashlib.sha256(reader.read_bytes()).hexdigest()==RP;body=[]
for st in ast.parse(reader.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
e={'__file__':str(reader)};exec(compile(ast.Module(body=body,type_ignores=[]),str(reader),'exec'),e);replay=e['ns']['replay']
def check(c,native=True):
 assert time.monotonic()-START<25
 assert c['parent_certificate_sha256']==PP and c['source_witness_sha256']==v['WP'] and c['cycle_outer_sha256']==v['CP']
 assert (c['source_P_term'],c['cycle_antecedent_term'])==(7415,8713)
 assert c['templates'][:97]==P['templates']and c['terms'][:len(P['terms'])]==P['terms']and len(c['templates'])==98 and len(c['terms'])<50000
 s=c['templates'][-1];assert c['roots']==['oldC3POuterSupport19To20'] and s['name']==c['roots'][0] and not(s['parameters']or s['guards'])
 assert len(s['proof'])==11937 and len(s['disequalities'])==62
 expected={'OldInverseC3P7415':v['Original'],'SupportAlignedOldC3P17_20':v['First'],'CyclePAntecedent8713':v['Target'],'UnchangedOldP0':v['f']['P0'],'CycleAntecedentP0':v['t']['P0']}
 assert set(c['definitions'])==set(expected)
 for k,a in expected.items():assert v['parse'](c,c['definitions'][k])==a
 assert v['parse'](c,s['output'])==('I',v['Original'],v['First'])
 assert v['fv'](v['parse'](c,s['output']))=={1,23}
 assert v['support_captures']==[] and v['First']!=v['Target']
 assert all(v['f'][k]==v['t'][k]for k in('Drow','Dsupport','Well','Subset'))
 assert v['f']['P0']==v['q19'][2][2][2][2]
 for a,b in s['disequalities']:assert c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]
 if native:return replay(c)
done,sizes,depths,counts=check(C);negative=[]
def reject(name,edit,native=False):
 b=copy.deepcopy(C);edit(b)
 try:replay(b)if native else check(b)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
 else:raise AssertionError(('accepted corruption',name))
reject('wrong cycle source',lambda c:c.__setitem__('cycle_outer_sha256','0'*64))
reject('wrong actual witness source',lambda c:c.__setitem__('source_witness_sha256','0'*64))
reject('wrong source field',lambda c:c.__setitem__('source_P_term',5042))
reject('changed generic parent',lambda c:c['templates'][0].__setitem__('output',0))
reject('claimed whole alignment',lambda c:c['definitions'].__setitem__('SupportAlignedOldC3P17_20',c['definitions']['CyclePAntecedent8713']))
reject('discarded original P0',lambda c:c['definitions'].__setitem__('UnchangedOldP0',c['definitions']['CycleAntecedentP0']))
reject('bare conclusion',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['SupportAlignedOldC3P17_20']))
reject('unpaid target conclusion',lambda c:c['templates'][-1].__setitem__('output',c['definitions']['CyclePAntecedent8713']))
for j in(0,15,30,45,61):reject('missing guard '+str(j),lambda c,j=j:c['templates'][-1]['disequalities'].pop(j),True)
reject('open hypothesis',lambda c:c['templates'][-1]['proof'][0].__setitem__('rule','HYP'),True)
def badmp(c):
 j,r=next((j,r)for j,r in enumerate(c['templates'][-1]['proof'])if r['rule']=='MP');r['args'][0]=j
reject('cyclic MP reference',badmp,True)
def badgen(c):
 r=next(r for r in c['templates'][-1]['proof']if r['rule']=='GEN'and c['terms'][r['args'][0]]==['NUM',20]);r['args'][0]=c['terms'].index(['NUM',19])
reject('GEN support20 replaced by19',badgen,True)
def badcall(c):
 r=next(r for r in c['templates'][-1]['proof']if r['rule']=='CALL'and len(r['args'][1])>0);r['args'][1][0]=c['terms'].index(['NUM',1])
reject('wrong native CALL actual',badcall,True)
assert time.monotonic()-START<25
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'C3_OLD_P_SUPPORT_ALPHA_SOURCE_AND_NATIVE_CHECK_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':CP,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'source_intake_sha256':ih,'native_reader_sha256':RP,'templates':len(done),'rows':11937,'guards':62,'negative_controls':negative,'fields_literal_after_paid_step':['Drow','Dsupport','Well','Subset'],'P0_preserved':True,'full_target_not_claimed':True,'seconds':time.monotonic()-START}
p=H/'native-c3-old-p-support-alpha-check.json';assert not p.exists();p.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
