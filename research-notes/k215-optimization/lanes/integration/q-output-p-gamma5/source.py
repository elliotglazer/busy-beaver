"""Exact output-P Gamma5 interfaces reconstructed from full pinned sources."""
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
 G0=g['conjuncts'](common)[5];ULT=g['conjuncts'](mp[-1])[5]
 assert G0==sub(g['at']('canonical',8745),33,28)and ULT==g['at']('fields',2376)
 assert I(ULT,G0)==cm[data['definitions']['gamma5_required']]
 def pa(j,x,y,a,b):
  v,z=pair(j,'Q');assert v==num(x);d,z=pair(sub(z,x,a));v,z=pair(z,'Q');assert v==num(y);return Q(a,I(d,Q(b,sub(z,y,b))))
 def exbody(j,v):
  q,f=pair(j);assert f==F;z,n=pair(q,'Q');assert z==num(v);b,f=pair(n);assert f==F;return b
 G1=pa(G0,35,36,30,31)
 d30,j=all_d(G1,30);d31,C0=all_d(j,31)
 e30,j=all_d(ULT,30);e31,C3=all_d(j,31)
 dr,j=both(sub(exbody(C0,37),37,32));C1=EX(32,AND(dr,EX(33,sub(exbody(j,38),38,33))))
 dr,j=both(exbody(C1,32));ds,wf0=both(exbody(j,33));W0,F0=both(wf0)
 er,j=both(exbody(C3,32));es,wf1=both(exbody(j,33));W1,F1=both(wf1)
 C2=EX(32,AND(er,EX(33,AND(es,wf0))))
 assert [d30,d31,e30,e31,dr,ds,er,es]==[D(*p)for p in [(30,36),(31,37),(30,31),(31,32),(32,38),(33,39),(32,33),(33,34)]]
 assert free(G0)==free(ULT)=={1,28};assert free(F0)==free(F1)=={1,28,30,31,32}
 parser=W/'lanes/integration/q-gamma0-independent-source-review/review_source.py';assert sha(parser)=='8bfb95310148c5bb82571c22681b2fcb1f99619e8bbb79f6ce0263ec5fcd0cf0'
 classes=[z for z in ast.parse(parser.read_text(encoding='utf-8-sig')).body if isinstance(z,ast.ClassDef)and z.name=='Read'];env=locals().copy();exec(compile(ast.Module(body=classes,type_ignores=[]),str(parser),'exec'),env);rd=env['Read']()
 for term,r,s in [(W0,32,33),(W1,32,33)]:rd.well(term,r,s)
 roles=[]
 for f,x,y in [(F0,39,40),(F1,34,35)]:
  xx,b=rd.alld(f);yy,b=rd.alld(b);assert(xx,yy)==(x,y);out,rhs=rd.iff(b);src,excluded=both(rhs)
  rd.app(out,32,x,y);rd.app(src,28,x,y);n1,n2=both(rd.neg(excluded));rd.nb(n1,x,30);rd.nb(n2,y,31)
  roles.append({'members':[x,y],'source_App':[28,x,y],'output_App':[32,x,y],'excluded_Nb_pair':[[x,30],[y,31]],'exclusion_polarity':'NOT(Nb(x,30) AND Nb(y,31))'})
 keys='G0 G1 ULT C0 C1 C2 C3 W0 W1 F0 F1 wf0 wf1 d30 d31 e30 e31 dr ds er es'.split()
 vals=locals().copy();ids={k:vals[k]for k in keys}
 @lru_cache(None)
 def to_ast(j):
  t=ts[j]
  if t[0]=='NUM':assert j==F;return ('F',)
  if t[0]in('R','E'):return (t[0],ts[t[1]][1],ts[t[2]][1])
  if t[0]=='I':return ('I',to_ast(t[1]),to_ast(t[2]))
  assert t[0]=='Q';return ('Q',ts[t[1]][1],to_ast(t[2]))
 defs={k:to_ast(v)for k,v in ids.items()}
 meta={'intake_sha256':IPIN,'canonical_X0_pin':g['PINS']['canonical'][1],'source_U_pin':g['PINS']['whole_u'][1],'field_intake_pin':g['PINS']['fields'][1],'source_positions':{'clause_index':5,'intermediate_gamma5':2376,'original_canonical_gamma5':8745,'intermediate_p0':2917,'canonical_p0':9286,'whole_p0_substitution':[33,28]},'free_labels':[1,28],'filter_roles':roles,'source_capture_events':g['source_captures'],'seconds':time.monotonic()-start}
 return defs,meta
if __name__=='__main__':
 d,m=source();m['status']='EXACT_OUTPUT_P_GAMMA5_SOURCE_PREFLIGHT';m['definition_names']=list(d)
 out=HERE/'source-preflight.json'
 with out.open('x',encoding='utf-8')as f:json.dump(m,f,indent=2);f.write('\n')
 print(json.dumps(m,indent=2))
