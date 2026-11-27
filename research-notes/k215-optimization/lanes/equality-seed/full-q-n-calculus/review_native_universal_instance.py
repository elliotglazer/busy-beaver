"""Independent finite UI supplier replay, preserving exact quantified premise."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2];T=ROOT/'lanes/k-schema/viable-alternative'
PIN='60c661f57b84b289be289f932c9fb5e048a7fbf60d1f2eb447767b028f569c03';PARENT='89932d741645a2add40089d7e10039f0d08b498d9441a0e5c617f74a777444f0'
def load(file,pin):
 raw=(T/file).read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=load('native-universal-instance-certificate.json',PIN);B=load('native-r-only-local-library.json',PARENT)
reader=HERE/'review_native_implication_transport.py';m=ast.parse(reader.read_text());fs=[n for n in m.body if isinstance(n,ast.FunctionDef)and n.name!='check'];core=copy.deepcopy(next(n for n in m.body if isinstance(n,ast.FunctionDef)and n.name=='check'))
end=next(i for i,n in enumerate(core.body)if isinstance(n,ast.Assert)and "cert['roots']"in ast.unparse(n.test));core.name='replay';core.body=core.body[1:end]+ast.parse('return proved,sizes,maxdepth,counts').body
ns={'lru_cache':lru_cache,'Counter':Counter};exec(compile(ast.fix_missing_locations(ast.Module(body=fs+[core],type_ignores=[])),str(reader),'exec'),ns)

def check(c):
 assert c['format']=='finite-native-universal-instance-v1'and c['parent_certificate_sha256']==PARENT
 assert c['source_pin']=='fbe5b7a86e142590cc8bbd919bcd32a3988c914e070933fd8b815e09da9a83c4'
 assert c['terms'][:len(B['terms'])]==B['terms']and c['templates'][:92]==B['templates']
 assert len(c['templates'])==94 and c['roots']==['universalSeriality','universalSelfInstanceFromVacuity']
 done,sizes,depths,counts=ns['replay'](c);ix={tuple(t):i for i,t in enumerate(c['terms'])}
 I=lambda a,b:ix[('I',a,b)];Q=lambda a,b:ix[('Q',a,b)];F=ix[('NUM',1)];N=lambda a:I(a,F);EX=lambda x,a:N(Q(x,N(a)))
 for n in c['roots']:
  s=done[n];assert len(s['parameters'])==2 and not s['guards']and not s['disequalities']
  x,a=s['parameters']
  expected=I(Q(x,a),EX(x,a))if n=='universalSeriality'else I(I(Q(x,a),Q(x,Q(x,a))),I(Q(x,a),a))
  assert s['output']==expected
  assert all(r['rule']in('CALL','GEN','H1','H5','H6','MP')for r in s['proof'])
 # Check exactly what is generalized, not just that the reference is earlier.
 serial=done['universalSeriality'];genrows=[r for r in serial['proof']if r['rule']=='GEN']
 assert len(genrows)==1
 x,a=serial['parameters'];r=genrows[0];assert r['args'][0]==x
 E=lambda a,b:ix[('E',a,b)]
 assert serial['proof'][r['args'][1]]['formula']==I(F,N(E(x,x)))
 assert not any(r['rule']=='GEN'for r in done['universalSelfInstanceFromVacuity']['proof'])
 return {'templates':94,'term_nodes':len(c['terms']),'new_GEN_rows':1,
 'roots':{n:{'tree_nodes':sizes[n],'tree_depth':depths[n],'compact_rows':len(done[n]['proof'])}for n in c['roots']},'rule_counts':dict(counts)}
r=check(C);negative=[]
for mode in('wrong_serial_target','omit_vacuity_premise','forward_GEN','wrong_H5_orientation','hidden_assumption','wrong_source','circular_CALL'):
 c=copy.deepcopy(C);s=c['templates'][-2];t=c['templates'][-1]
 if mode=='wrong_serial_target':s['output']=s['parameters'][1]
 elif mode=='omit_vacuity_premise':t['output']=c['terms'][t['output']][2]
 elif mode=='forward_GEN':
  j,row=next((j,row)for j,row in enumerate(s['proof'])if row['rule']=='GEN');row['args'][1]=j
 elif mode=='wrong_H5_orientation':
  row=next(row for row in s['proof']if row['rule']=='H5');row['args'][1]=s['parameters'][1]
 elif mode=='hidden_assumption':s['proof'][0]['rule']='HYP'
 elif mode=='wrong_source':c['source_pin']='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 else:
  row=next(row for row in s['proof']if row['rule']=='CALL');row['args'][0]=s['name']
 try:check(c)
 except(AssertionError,KeyError,IndexError,ValueError):negative.append(mode)
 else:raise AssertionError(('bad UI certificate accepted',mode))
r.update(utc=datetime.now(timezone.utc).isoformat(),status='INDEPENDENT_FINITE_UNIVERSAL_INSTANCE_SUPPLIER_PASS',certificate_sha256=PIN,parent_sha256=PARENT,negative_controls=negative,scope='Exact finite Q219 seriality and self-instantiation conditional on explicit vacuity. Uniform arithmetic UI composition and Q218 rebase are separate.')
(HERE/'native-universal-instance-independent-check.json').write_text(json.dumps(r,indent=2)+'\n',encoding='utf-8');print(json.dumps(r))
