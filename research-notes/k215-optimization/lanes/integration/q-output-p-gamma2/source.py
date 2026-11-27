"""Exact output-P Gamma2 interfaces reconstructed from full pinned sources."""
from pathlib import Path
from functools import lru_cache
import ast,hashlib,json,time
HERE=Path(__file__).resolve().parent;W=HERE.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus';K=W/'lanes/k-schema/viable-alternative';M=W/'lanes/logical-basis/bb195-metatheory'
IPIN='2be21faced617af54569fff9584de5d31241d98400f58a3d39c558d334b7f2aa'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def source():
 start=time.monotonic();base=W/'lanes/integration/q-parameter-well-review/review_parameter_well.py';assert sha(base)=='fa374c55eb4831e2abda73591a2b4258336acf48903fd86930ff27a7438d853b'
 text=base.read_text();g={'__file__':str(base)};exec(compile(text.split('r=source_check(c);source_negatives=[]')[0],str(base),'exec'),g)
 ts=g['ts'];mk=g['mk'];num=g['num'];I=g['imp'];Q=g['quant'];F=g['F'];pair=g['pair'];both=g['both'];free=g['free'];sub=g['replace_free'];all_d=g['all_d']
 N=lambda a:I(a,F);AND=lambda a,b:N(I(a,N(b)));EX=lambda z,a:N(Q(z,N(a)));R=lambda a,b:mk('R',num(a),num(b));D=lambda r,p:Q(p,I(R(1,p),R(r,p)))
 manifest=W/'lanes/integration/q-canonical-output-p-intake/output-p-intake.json';assert sha(manifest)==IPIN;data=json.loads(manifest.read_bytes());cm=g['load_dag'](data)
 P=g['new_f'][7];T=g['old_f'][7];assert P==g['at']('canonical',9292)and T==g['at']('fields',2923)
 cp=g['p_parts'](P);mp=g['p_parts'](T);assert cp[:2]==(33,34)and mp[:2]==(28,29)
 common=sub(cp[-1],33,28);assert sub(common,34,29)==common
 assert common==cm[data['definitions']['RetainedCanonicalP0']]and mp[-1]==cm[data['definitions']['IntermediateP0_2917']]
 G0=g['conjuncts'](common)[2];ULT=g['conjuncts'](mp[-1])[2]
 assert G0==sub(g['at']('canonical',8644),33,28)and ULT==g['at']('fields',2249)
 assert I(ULT,G0)==cm[data['definitions']['gamma2_required']]
 def pa(j,x,y,a,b):
  v,z=pair(j,'Q');assert v==num(x);d,z=pair(sub(z,x,a));v,z=pair(z,'Q');assert v==num(y);return Q(a,I(d,Q(b,sub(z,y,b))))
 def exbody(j,v):
  q,f=pair(j);assert f==F;z,n=pair(q,'Q');assert z==num(v);b,f=pair(n);assert f==F;return b
 G1=pa(G0,35,36,30,31)
 d30,j=all_d(G1,30);d31,j=all_d(j,31);WA0,S0=pair(j)
 S1=pa(S0,37,38,32,33)
 d32,j=all_d(S1,32);d33,j=all_d(j,33);WB0,C0=pair(j)
 e30,j=all_d(ULT,30);e31,j=all_d(j,31);WA1,S3=pair(j)
 e32,j=all_d(S3,32);e33,j=all_d(j,33);WB1,C3=pair(j)
 dr,j=both(sub(exbody(C0,39),39,34));C1=EX(34,AND(dr,EX(35,sub(exbody(j,40),40,35))))
 dr,j=both(exbody(C1,34));ds,wf0=both(exbody(j,35));W0,F0=both(wf0)
 er,j=both(exbody(C3,34));es,wf1=both(exbody(j,35));W1,F1=both(wf1)
 C2=EX(34,AND(er,EX(35,AND(es,wf0))))
 assert [d30,d31,d32,d33,e30,e31,e32,e33,dr,ds,er,es]==[D(*p)for p in [(30,36),(31,37),(32,38),(33,39),(30,31),(31,32),(32,33),(33,34),(34,40),(35,41),(34,35),(35,36)]]
 assert free(G0)==free(ULT)=={1,28};assert free(F0)==free(F1)=={1,28,30,32,34}
 parser=W/'lanes/integration/q-gamma0-independent-source-review/review_source.py';assert sha(parser)=='8bfb95310148c5bb82571c22681b2fcb1f99619e8bbb79f6ce0263ec5fcd0cf0'
 classes=[z for z in ast.parse(parser.read_text(encoding='utf-8-sig')).body if isinstance(z,ast.ClassDef)and z.name=='Read'];env=locals().copy();exec(compile(ast.Module(body=classes,type_ignores=[]),str(parser),'exec'),env);rd=env['Read']()
 for term,r,s in [(WA0,30,31),(WA1,30,31),(WB0,32,33),(WB1,32,33),(W0,34,35),(W1,34,35)]:rd.well(term,r,s)
 roles=[]
 for f,x,y in [(F0,41,42),(F1,36,37)]:
  xx,b=rd.alld(f);yy,b=rd.alld(b);assert(xx,yy)==(x,y)
  out,rhs=rd.iff(b);src,disj=both(rhs);na,pb=pair(disj);pa,falsity=pair(na);assert falsity==F
  rd.app(out,34,x,y);rd.app(src,28,x,y);rd.app(pa,30,x,y);rd.app(pb,32,x,y)
  roles.append({'members':[x,y],'source_row':28,'output_row':34,'A':[30,x,y],'B':[32,x,y],'filter':'source AND (A OR B)'})
 # These full native export formulas must match literally before any reuse.
 reuse={
  'first_well':('6eb588042d36131086c992af5084fb110b512c8b63b5f5e3472e33b37ced67a7',I(WA0,WA1)),
  'second_well':('cd47193f0dc5a7c4bf6502f650409500620722f291ab9b542cb1972128cdc800',I(WB0,WB1)),
  'output_well':('428647b2b9c3472a61e9d6023a2a9e780c843ef793b4421314484d4d78db228e',I(W1,W0))}
 for key,(pin,expected)in reuse.items():
  path=W/'lanes/integration/q-output-p-gamma8'/('native-output-gamma8-'+key+'-certificate.json')
  raw=path.read_bytes();assert len(raw)<3*1048576 and sha(path)==pin
  lib=json.loads(raw);assert len(lib['terms'])<50000;lm=g['load_dag'](lib)
  root=lib['templates'][-1];assert not root['parameters']and not root['guards']and lm[root['output']]==expected
 keys='G0 G1 ULT S0 S1 S3 WA0 WA1 WB0 WB1 C0 C1 C2 C3 W0 W1 F0 F1 wf0 wf1 d30 d31 d32 d33 e30 e31 e32 e33 dr ds er es'.split()
 vals=locals().copy();ids={k:vals[k]for k in keys}
 @lru_cache(None)
 def to_ast(j):
  t=ts[j]
  if t[0]=='NUM':assert j==F;return ('F',)
  if t[0]in('R','E'):return (t[0],ts[t[1]][1],ts[t[2]][1])
  if t[0]=='I':return ('I',to_ast(t[1]),to_ast(t[2]))
  assert t[0]=='Q';return ('Q',ts[t[1]][1],to_ast(t[2]))
 defs={k:to_ast(v)for k,v in ids.items()}
 meta={'intake_sha256':IPIN,'canonical_X0_pin':g['PINS']['canonical'][1],'source_U_pin':g['PINS']['whole_u'][1],'field_intake_pin':g['PINS']['fields'][1],'source_positions':{'clause_index':2,'intermediate_gamma2':2249,'original_canonical_gamma2':8644,'intermediate_p0':2917,'canonical_p0':9286,'whole_p0_substitution':[33,28]},'free_labels':[1,28],'filter_roles':roles,'exact_reused_well_pins':{k:v[0]for k,v in reuse.items()},'source_capture_events':g['source_captures'],'seconds':time.monotonic()-start}
 return defs,meta
if __name__=='__main__':
 d,m=source();m['status']='EXACT_OUTPUT_P_GAMMA2_SOURCE_PREFLIGHT';m['definition_names']=list(d)
 out=HERE/'source-preflight.json'
 with out.open('x',encoding='utf-8')as f:json.dump(m,f,indent=2);f.write('\n')
 print(json.dumps(m,indent=2))
