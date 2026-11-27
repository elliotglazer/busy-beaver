"""P/U definition identity checks against accepted actual native definitions."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import ast,json,hashlib,copy,importlib.util,time
H=Path(__file__).resolve().parent;W=H.parents[2];M=W/'lanes/logical-basis/bb195-metatheory'
def read(p,pin):
 raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==pin;return json.loads(raw)
C=read(H/'pu-definition-block-v1.json','576220ca82806a43fd7e237924b2524ba83d948b922b7af66823217df86d3d56')
P0=read(M/'native-empty-gamma11-p0-certificate.json','d1ff17aa1193b15c8664d3b30e64927d89285a3a1c9a26ea2133947641ffa008')
P=read(M/'native-empty-p-domain-certificate.json','845078a073f85ff0dcaf6224f772a397d081b8fb91cbdcca8911d131ae2c0042')
U=read(W/'review/q218-u-integration/native-empty-p-u-domain-certificate.json','0c49267cd2c5deaf6035cbbe401f41c68029a63381106523a6d110e41f532694')
p=H/'expand_pu_definition_block_v1.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='e2babb3a6b82bc3d8a9a4b6d9d161d302fa3bf5e83ecf64cff26c36fee9a93d8'
spec=importlib.util.spec_from_file_location('pu_expander_test_v1',p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
# Use the already separate binding reader, with an explicit per-file state cap.
old=H/'check_supported_definition_block_v1.py';tree=ast.parse(old.read_text());env={'lru_cache':lru_cache,'interner':{}}
exec(compile(ast.Module(body=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in ('intern','reader')],type_ignores=[]),str(old),'exec'),env)
canon,fv=env['reader'](C['terms']);comparisons=[]
for block,name,key in [(P0,'P0_bound11','P0_bound11'),(P,'P_row3','P_row3'),(U,'U_row3','U_row3')]:
 other,_=env['reader'](block['terms']);assert canon(C['roots'][name])==other(block['definitions'][key]);comparisons.append(name)
other,_=env['reader'](P0['terms'])
for j in range(11):assert canon(C['gamma_clauses_bound11'][j])==other(P0['definitions']['GammaClauses'][j]);comparisons.append('Gamma_clause_'+str(j))
expected={'P0_bound11':{1,11},'P_row3':{1,3},'PDomain_row3support4':{1,3,4},'U_row3':{1,3},'UDomain_row3support4':{1,3,4}}
for name,values in expected.items():assert fv(C['roots'][name])==values
# Exact domain wrappers preserve both support typing and the P predicate.
ts=C['terms'];pool={tuple(t):j for j,t in enumerate(ts)};f=pool['NUM',1]
I=lambda a,b:pool['I',a,b];N=lambda a:I(a,f);And=lambda a,b:N(I(a,N(b)))
e=m.PUExpander([1,3,4,11,12]);R=(3,4);guard=e.RelGuard(R);dP=e.PDomain(R);dU=e.UDomain(R);ca,_=env['reader'](e.terms)
assert ca(dP)==canon(C['roots']['PDomain_row3support4']);assert ca(dU)==canon(C['roots']['UDomain_row3support4'])
# Different global free-label set and probe must change only bound names.
e2=m.PUExpander([1,3,4,11,12,83],probe=8192);x=e2.U(R);c2,_=env['reader'](e2.terms);assert c2(x)==canon(C['roots']['U_row3']);comparisons.append('U_ambient_alpha')
# All output positions form a positive I/R/Q DAG; no opaque Gamma/P/U atom.
for j,t in enumerate(ts):
 assert t[0] in ('NUM','I','Q','R')
 if t[0]=='NUM':assert type(t[1])is int and t[1]>0
 else:assert len(t)==3 and all(type(k)is int and 0<=k<j for k in t[1:])
 assert not(t[0] in ('Q','R') and any(ts[k][0]!='NUM' for k in (t[1:2] if t[0]=='Q' else t[1:])))
negative=[]
for name,fn in [('negative_gamma',lambda:e.Gamma(-1,3,11,((3,4),))),('too_many_params',lambda:e.Gamma(4,3,11,((3,4),))),('missing_relation_support',lambda:e.Gamma(0,3,11,((3,),))),('unscoped_object_param',lambda:e.Gamma(5,3,11,(999,12))),('depth_cap',lambda:m.PUExpander([1,3,4],depth_cap=5).U((3,4))),('node_cap',lambda:m.PUExpander([1,3,4],node_cap=100).P((3,4)))]:
 try:fn()
 except (ValueError,m.m.Limit):negative.append(name)
 else:raise AssertionError(name)
# Replace final U by P, and swap two distinct Gamma clauses: both identity tests fail.
assert canon(C['roots']['U_row3'])!=canon(C['roots']['P_row3']);negative.append('omit_union_body')
assert canon(C['gamma_clauses_bound11'][0])!=canon(C['gamma_clauses_bound11'][1]);negative.append('swap_positive_negative_gamma')
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'PU_DEFINITION_BLOCK_IDENTITY_PASS','expander_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'definition_sha256':'576220ca82806a43fd7e237924b2524ba83d948b922b7af66823217df86d3d56','nodes':len(ts),'canonical_nodes':len(env['interner']),'comparison_count':len(comparisons),'comparisons':comparisons,'negative_controls':negative,'free_labels':{k:sorted(v) for k,v in expected.items()},'scope':'Exact definition identity through P/U, not native alpha derivations or final cardinal D/J/E0 proof.'}
out=H/'pu-definition-block-v1-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
