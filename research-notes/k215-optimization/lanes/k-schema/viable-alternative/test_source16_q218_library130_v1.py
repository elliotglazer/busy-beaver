"""Small boundary and semantic tests for source16 Q218130. No proof expansion."""
from pathlib import Path
from datetime import datetime,timezone
import copy,hashlib,importlib.util,json
H=Path(__file__).resolve().parent;p=H/'source16-q218-library130-v1.py';spec=importlib.util.spec_from_file_location('source130',p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
# Layout-only rows test every possible kind, especially IDs127,128,129.
layout=[m.call(k,[0]*len(s['parameters']),f=0) for k,s in enumerate(m.TEMPLATES)]
pk=m.encode(layout,width=8);decoded,roots=m.decode(pk);assert decoded==layout and roots==(129,130)
assert [decoded[k][1] for k in (127,128,129)]==[127,128,129]
layout_only={'kinds':130,'last_three':[m.TEMPLATES[k]['name'] for k in (127,128,129)],'width':8,'radix':256,'packet_bits':pk['value'].bit_length(),'semantic_claim':False}
# A tiny real CALL and genuine native AX/GEN/MP chain exercise semantic branches.
rows=[m.call(12,[0,0])];callpk=m.encode(rows);assert m.validate(callpk)['status']=='valid'
def ax(head,*args):return [m.AX,head,m.Evaluator().primitive(head,list(args)),0,0,0,*args,*([0]*(6-len(args))),len(args),0,0,0]
e=m.Evaluator();rs=[ax(9,0,0,0,0)];rs.append([m.GEN,0,e.Q(0,rs[0][2]),0,0,0,*([0]*10)]);rs.append(ax(6,0,0,0))
def addmp(p,q):
 f=next(x for x in range(1000) if e.I(rs[q][2],x)==rs[p][2]);rs.append([m.MP,0,f,p,q,0,*([0]*10)])
addmp(2,1);addmp(3,1)
chain=m.encode(rs,roots=(3,4));chainresult=m.validate(chain);assert chainresult['status']=='valid'
# All nine native AX forms, including the exact Q218 GATE, remain admitted.
axioms=[]
for kind,args in {1:(0,0),2:(0,1,0),3:(0,1,2),4:(0,1,2),5:(0,1),6:(0,0,0),7:(0,1),8:(0,0,1),9:(0,0,0,0)}.items():
 packet=m.encode([ax(kind,*args)]);r=m.validate(packet);assert r['status']=='valid';axioms.append({'head':kind,'packet_bits':packet['value'].bit_length()})
# Old95 with a genuinely valid width4 packet upgrades losslessly to width8.
oldrows=[m.call(0,[0,0,0])];old=m.encode(oldrows,width=4,min_width=4,kind_count=95);new=m.upgrade95(old)
assert new['width']==8 and m.decode(new)[0]==oldrows and m.validate(new)['status']=='valid'
# Structural decodability never grants logical validity to arbitrary CALL129 data.
last=m.encode([m.call(129,[0]*5,f=0)]);lastresult=m.validate(last);assert lastresult['status']=='invalid' and 'guard' in lastresult['reason']
negative=[]
def rejects(name,fn):
 try:fn()
 except (m.Invalid,m.Limit,ValueError,IndexError):negative.append(name)
 else:raise AssertionError(name)
for k in (128,129):rejects('id'+str(k)+'_width7',lambda k=k:m.encode([layout[k]],width=7,min_width=4))
rejects('kind130',lambda:m.call(130,[],f=0));rejects('negative_kind',lambda:m.call(-1,[],f=0));rejects('boolean_kind',lambda:m.call(True,[],f=0))
for name,field,value in [('arity',12,0),('padding',15,1),('call_premise',3,1),('tag4',0,4),('negative_field',2,-1),('boolean_field',2,True),('unused_arg',11,1)]:
 bad=copy.deepcopy(rows);bad[0][field]=value;rejects(name,lambda bad=bad:m.encode(bad))
for name,changes in [('width7_policy',{'width':7}),('bad_root',{'root0':1}),('bad_second_root',{'root1':2}),('high_tail',{'value':callpk['value']+(1<<(16*callpk['width']))})]:
 bad=dict(callpk);bad.update(changes);rejects(name,lambda bad=bad:m.decode(bad))
bad=copy.deepcopy(rs);bad[1][3]=1;rejects('forward_GEN',lambda:m.encode(bad))
bad=copy.deepcopy(rows);bad[0][2]+=1;assert m.validate(m.encode(bad))['status']=='invalid';negative.append('wrong_CALL_output')
bad=copy.deepcopy(rs);bad[-1][2]+=1;assert m.validate(m.encode(bad))['status']=='invalid';negative.append('wrong_MP_output')
bad=copy.deepcopy(rs);bad[1][2]+=1;assert m.validate(m.encode(bad))['status']=='invalid';negative.append('wrong_GEN_output')
rejects('upgrade_non95_kind',lambda:m.upgrade95(last))
cap=[]
oldlimit=m.MAX_NUMERAL_BITS;m.MAX_NUMERAL_BITS=4
try:
 packet=m.encode([layout[12]]);packetrows=m.decode(packet)[0]
 # Use a fixed valid formula requiring more than4 bits, not a fabricated proof.
 bigger=m.encode([ax(7,0,1)])
except m.Limit:cap.append('numeral preflight')
finally:m.MAX_NUMERAL_BITS=oldlimit
oldlimit=m.MAX_PACKET_BITS;m.MAX_PACKET_BITS=64
try:rejects('packet_cap',lambda:m.encode(rows));cap.append('packet bound')
finally:m.MAX_PACKET_BITS=oldlimit
# Record exact fixed CALL inventory; no implicit extension past129.
manifest={'format':'source16-q218-library130-v1','library_sha256':m.LIBRARY_PIN,'old95_sha256':m.OLD95_PIN,'codec_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'field_count':16,'minimum_width':8,'minimum_radix':256,'call_kind_min':0,'call_kind_max':129,'kind_count':130,'old95_mapping':list(range(95)),'call_kinds':[{'id':j,'name':s['name'],'arity':len(s['parameters']),'output_term':s['output'],'order_guard_count':len(s['guards']),'disequality_count':len(s['disequalities'])} for j,s in enumerate(m.TEMPLATES)]}
mp=H/'source16-q218-library130-manifest.json';assert not mp.exists();mp.write_text(json.dumps(manifest,indent=2)+'\n')
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'BOUNDED_SOURCE16_Q218130_PASS','codec_sha256':manifest['codec_sha256'],'test_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'library_sha256':m.LIBRARY_PIN,'manifest_sha256':hashlib.sha256(mp.read_bytes()).hexdigest(),'layout_only':layout_only,'valid_cases':{'CALL':m.validate(callpk),'AX_GEN_MP':chainresult,'individual_AX_heads':axioms,'old95_width4_to130_width8':True},'kind129_dummy_semantics':lastresult,'negative_controls':negative,'cap_controls':cap,'maximum_saved_layout_bits':pk['value'].bit_length(),'scope':'Bounded source16 codec and actual small rule checks. Layout tests of all130 IDs are not proofs of their arbitrary zero instances. No full-Q history, expanded proof tree, or kernel theorem.'}
out=H/'source16-q218-library130-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
