"""Independent bounded source reconstruction for canonical output-P outer steps."""
from pathlib import Path
from functools import lru_cache
import hashlib,json,time
HERE=Path(__file__).resolve().parent;W=HERE.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def read_source():
 start=time.monotonic();base=W/'lanes/integration/q-parameter-well-review/review_parameter_well.py'
 assert sha(base)=='fa374c55eb4831e2abda73591a2b4258336acf48903fd86930ff27a7438d853b'
 s=base.read_text();cut='r=source_check(c);source_negatives=[]';assert s.count(cut)==1
 g={'__file__':str(base)};exec(compile(s.split(cut)[0],str(base),'exec'),g)
 p=W/'lanes/integration/q-canonical-output-p-intake/output-p-intake.json';pin='2be21faced617af54569fff9584de5d31241d98400f58a3d39c558d334b7f2aa'
 assert sha(p)==pin and p.stat().st_size<3*1048576
 c=json.loads(p.read_bytes());assert len(c['terms'])<50000;cm=g['load_dag'](c)
 I,Q,sub,split,num,free,ts=[g[k]for k in ['imp','quant','replace_free','pair','num','free','ts']]
 P=g['new_f'][7];T=g['old_f'][7];assert P==g['at']('canonical',9292) and T==g['at']('fields',2923)
 v,b=split(P,'Q');assert v==num(33);Pf=Q(28,sub(b,33,28));_,b=split(Pf,'Q');dr,InnerOld=split(b)
 v,b=split(InnerOld,'Q');assert v==num(34);InnerNew=Q(29,sub(b,34,29));Pa=Q(28,I(dr,InnerNew))
 defs={'CanonicalOutputP9292':P,'CanonicalOutputPFirstAligned':Pf,'CanonicalOutputPBothAligned':Pa,'CanonicalSecondBinderBefore':InnerOld,'CanonicalSecondBinderAfter':InnerNew}
 req={'target_outer_first_reverse_required':I(Pf,P),'target_outer_second_reverse_required':I(Pa,Pf),'target_inner_second_reverse_required':I(InnerNew,InnerOld)}
 for k,v in {**defs,**req}.items():assert cm[c['definitions'][k]]==v
 assert free(P)==free(Pf)==free(Pa)=={1,31}
 assert free(InnerOld)==free(InnerNew)=={1,28,31}
 R=lambda a,b:g['mk']('R',num(a),num(b));D=lambda r,p:Q(p,I(R(1,p),R(r,p)))
 parts=g['p_parts'];assert parts(P)[2:4]==(D(33,34),D(34,35));assert parts(Pf)[2:4]==(D(28,34),D(34,35));assert parts(Pa)[2:4]==(D(28,34),D(29,35))
 assert parts(Pa)[-1]==sub(g['at']('canonical',9286),33,28)
 assert sub(parts(Pa)[-1],34,29)==parts(Pa)[-1]
 @lru_cache(None)
 def reach(j):
  t=ts[j];return frozenset([j]) if t[0]=='NUM'else frozenset([j])|reach(t[1])|reach(t[2])
 @lru_cache(None)
 def tree(j):
  t=ts[j];return 1 if t[0]=='NUM'else 1+tree(t[1])+tree(t[2])
 report={'status':'EXACT_OUTPUT_P_OUTER_SOURCE_ONLY','intake_sha256':pin,'source_reader_sha256':sha(base),'canonical_source_sha256':g['PINS']['canonical'][1],'intermediate_fields_sha256':g['PINS']['fields'][1],'source_positions':{'canonical_root':9457,'canonical_u':9325,'canonical_output_p':9292,'canonical_p0':9286,'intermediate_output_p':2923},'reverse_changes':[[29,34],[28,33]],'staged_domains':{'CanonicalOutputP9292':[[33,34],[34,35]],'CanonicalOutputPFirstAligned':[[28,34],[34,35]],'CanonicalOutputPBothAligned':[[28,34],[29,35]]},'capture_events':g['source_captures'],'interfaces':{k:{'free_labels':sorted(free(v)),'unique_dag_nodes':len(reach(v)),'tree_size_computed_without_expansion':tree(v)}for k,v in defs.items()},'required_leaf_names':list(req),'seconds':time.monotonic()-start}
 return c,list(defs),report
if __name__=='__main__':
 c,names,r=read_source();out=HERE/'source-preflight.json'
 with out.open('x',encoding='utf-8')as f:json.dump(r,f,indent=2);f.write('\n')
 print(json.dumps(r,indent=2))
