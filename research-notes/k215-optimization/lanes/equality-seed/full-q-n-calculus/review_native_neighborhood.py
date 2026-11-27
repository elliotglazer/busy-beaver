"""Independent finite neighborhood equivalence and R-congruence replay."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime,timezone
import ast,copy,hashlib,json
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2];D=ROOT/'lanes/k-schema/viable-alternative'
PARENT='89932d741645a2add40089d7e10039f0d08b498d9441a0e5c617f74a777444f0'
PINS={'native-neighborhood-equivalence.json':'f54e616f22a62e3e83be91c18a76887781742684e99993be8947e9ad610a8cef',
'native-neighborhood-congruence.json':'821c5cb2718fd75dfcd17b921c26471d4a2cda9f0c407f7b71679565f42504b2'}
def read(fn,pin):
 raw=(D/fn).read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
B=read('native-r-only-local-library.json',PARENT);EQ=read('native-neighborhood-equivalence.json',PINS['native-neighborhood-equivalence.json']);CG=read('native-neighborhood-congruence.json',PINS['native-neighborhood-congruence.json'])
reader=HERE/'review_native_implication_transport.py';mod=ast.parse(reader.read_text());fs=[n for n in mod.body if isinstance(n,ast.FunctionDef)and n.name!='check'];core=copy.deepcopy(next(n for n in mod.body if isinstance(n,ast.FunctionDef)and n.name=='check'))
end=next(i for i,n in enumerate(core.body)if isinstance(n,ast.Assert)and "cert['roots']"in ast.unparse(n.test));core.name='replay';core.body=core.body[1:end]+ast.parse('return proved,sizes,maxdepth,counts').body
ns={'lru_cache':lru_cache,'Counter':Counter};exec(compile(ast.fix_missing_locations(ast.Module(body=fs+[core],type_ignores=[])),str(reader),'exec'),ns)

def check(c,which):
 assert c['parent_certificate_sha256']==PARENT and c['source_pin']=='fbe5b7a86e142590cc8bbd919bcd32a3988c914e070933fd8b815e09da9a83c4'
 assert c['terms'][:len(B['terms'])]==B['terms']and c['templates'][:92]==B['templates']
 assert c['format']=='finite-native-neighborhood-'+which+'-v1'
 done,sizes,depths,counts=ns['replay'](c);ix={tuple(t):i for i,t in enumerate(c['terms'])}
 I=lambda a,b:ix[('I',a,b)];R=lambda a,b:ix[('R',a,b)];Q=lambda a,b:ix[('Q',a,b)];F=ix[('NUM',1)]
 N=lambda a:I(a,F);And=lambda a,b:N(I(a,N(b)));Iff=lambda a,b:And(I(a,b),I(b,a))
 Nb=lambda a,b,q:And(Q(q,Iff(R(a,q),R(b,q))),Q(q,Iff(R(q,a),R(q,b))))
 if which=='equivalence':
  roots=['neighborhoodReflexiveNative','neighborhoodSymmetricNative','neighborhoodTransitiveNative']
  assert len(c['templates'])==98 and c['roots']==roots
  for name in roots:
   s=done[name];assert s['guards']==s['disequalities']==[]
   if name==roots[0]:a,q=s['parameters'];expected=Nb(a,a,q)
   elif name==roots[1]:a,b,q=s['parameters'];expected=I(Nb(a,b,q),Nb(b,a,q))
   else:a,b,d,q=s['parameters'];expected=I(Nb(a,b,q),I(Nb(b,d,q),Nb(a,d,q)))
   assert s['output']==expected
  # Exact pointwise helper meanings are also checked rather than inferred by names.
  s=done['iffReflexiveNative'];a,=s['parameters'];assert s['output']==Iff(a,a)
  s=done['iffSymmetricNative'];a,b=s['parameters'];assert s['output']==I(Iff(a,b),Iff(b,a))
  s=done['iffTransitiveNative'];a,b,d=s['parameters'];assert s['output']==I(Iff(a,b),I(Iff(b,d),Iff(a,d)))
  assert all(s['guards']==s['disequalities']==[]for s in c['templates'][92:])
 else:
  roots=['neighborhoodRowCongruence','neighborhoodColumnCongruence','neighborhoodBinaryCongruence']
  assert len(c['templates'])==96 and c['roots']==roots
  for name in roots:
   s=done[name];assert s['guards']==[]
   if name==roots[0]:
    a,b,d,q=s['parameters'];expected=I(Nb(a,b,q),I(R(a,d),R(b,d)));neq=[[q,a],[q,b],[q,d]]
   elif name==roots[1]:
    b,d,e,q=s['parameters'];expected=I(Nb(d,e,q),I(R(b,d),R(b,e)));neq=[[q,b],[q,d],[q,e]]
   else:
    a,b,d,e,q=s['parameters'];expected=I(Nb(a,b,q),I(Nb(d,e,q),I(R(a,d),R(b,e))));neq=[[q,a],[q,b],[q,d],[q,e]]
   assert s['output']==expected and s['disequalities']==neq
  s=done['iffForwardProjection'];a,b=s['parameters'];assert s['output']==I(Iff(a,b),I(a,b))and s['guards']==s['disequalities']==[]
 new=c['templates'][92:]
 assert all(r['rule']in('CALL','GEN','H1','H6','MP')for s in new for r in s['proof'])
 assert all(r['args'][0]not in('universalSeriality','universalSelfInstanceFromVacuity')for s in new for r in s['proof']if r['rule']=='CALL')
 # Every new GEN is checked again for an earlier closed row, with no HYP in any export.
 gen=sum(r['rule']=='GEN'for s in new for r in s['proof'])
 return {'templates':len(done),'terms':len(c['terms']),'new_GEN_rows':gen,'roots':{n:{'compact_rows':len(done[n]['proof']),'tree_nodes':sizes[n],'tree_depth':depths[n]}for n in roots},'rule_counts':dict(counts)}
results={'equivalence':check(EQ,'equivalence'),'congruence':check(CG,'congruence')}
negative=[]
for which,c0,mode in [('equivalence',EQ,'wrong_transitive_endpoint'),('equivalence',EQ,'extra_guard'),('equivalence',EQ,'forward_GEN'),('equivalence',EQ,'HYP'),('congruence',CG,'drop_probe_guard'),('congruence',CG,'add_argument_disequality'),('congruence',CG,'reverse_congruence'),('congruence',CG,'pending_UI_dependency'),('congruence',CG,'forward_GEN')]:
 c=copy.deepcopy(c0);s=c['templates'][-1]
 if mode=='wrong_transitive_endpoint':s['output']=c['templates'][-2]['output']
 elif mode=='extra_guard':s['guards']=[[s['parameters'][0],s['parameters'][1]]]
 elif mode=='forward_GEN':
  s=next(s for s in c['templates'][92:]if any(r['rule']=='GEN'for r in s['proof']))
  j,r=next((j,r)for j,r in enumerate(s['proof'])if r['rule']=='GEN');r['args'][1]=j
 elif mode=='HYP':s['proof'][0]['rule']='HYP'
 elif mode=='drop_probe_guard':s['disequalities'].pop()
 elif mode=='add_argument_disequality':s['disequalities'].append(s['parameters'][:2])
 elif mode=='reverse_congruence':s['output']=s['parameters'][0]
 elif mode=='pending_UI_dependency':
  r=next(r for r in s['proof']if r['rule']=='CALL');r['args'][0]='universalSeriality'
 try:check(c,which)
 except(AssertionError,KeyError,IndexError,ValueError):negative.append(which+':'+mode)
 else:raise AssertionError(('invalid N certificate accepted',which,mode))
r={'utc':datetime.now(timezone.utc).isoformat(),'status':'INDEPENDENT_NEIGHBORHOOD_EQUIVALENCE_AND_CONGRUENCE_PASS','pins':PINS,'results':results,'negative_controls':negative,'scope':'Finite exact Q219 neighborhood equivalence and guarded R-congruence proofs. No alpha-coherent source equality interpretation or full Q bridge is inferred.'}
(HERE/'native-neighborhood-independent-check.json').write_text(json.dumps(r,indent=2)+'\n',encoding='utf-8');print(json.dumps(r))
