from pathlib import Path
import sys,json,itertools,hashlib
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent;L=H.parents[1];sys.path.insert(0,str(L/'formula-encoding/pa196-backend'));import baseline as e
heads=e.parse(e.tree,503,2258)[0]
def rename(f,m):
 if isinstance(f,str):return m.get(f,f)
 return (f[0],rename(f[1],m),rename(f[2],m))
out=[]
for i,(f,lo,hi) in enumerate(heads,1):
 roles='ab' if i in (1,5) else 'abc';variants=[]
 for p in itertools.permutations(roles):
  m=dict(zip(roles,p));m.update({r:r for r in 'abc' if r not in m});inv={v:k for k,v in m.items()}
  target=rename(f,m);assert rename(target,inv)==f
  variants.append({'old_role_to_new_role':m,'new_role_value_from_old_role':inv,'AST':target,'postfix_tokens':e.postfix(target),'identity':all(m[k]==k for k in m),'primitive_word_length':sum(len(e.flat(e.mac[t]))for t in e.postfix(target))})
 out.append({'head':i,'source_span':[lo,hi],'original_AST':f,'variants':variants})
result={'status':'AST_AND_SELECTOR_MANIFEST_ONLY','source_sha256':hashlib.sha256(e.s.compact(e.rows)).hexdigest(),'role_meaning':{'a':'H=old_h+y, register5','b':'D=old_d+x, register4','c':'A=raw selector, register3'},'variant_count_including_per_head_identity':sum(len(x['variants'])for x in out),'nonidentity_coordinate_variants':sum(not v['identity']for x in out for v in x['variants']),'selector_rule':'To recover an original head instance with values v(r), assign physical role pi(r) the value v(r). Use the existing reset-and-select command construction; one raw AX step does not independently set arbitrary cache values.','unchanged':'rho8, initial generalization family, EqVac, MemVac, qGate, AX guard, all driver/MP/startup instructions','calibration':'Each local role map is a bijection of the unrestricted numeric parameters of one logical axiom family. It changes the enumeration order only. The inverse map recovers every old instance literally, with no formula-code translation or logical exchange lemma.','prior_scope':'Read original-PA price_exchanges.py, emitter narrow.py, orders.py and final_dp.py. They cover antecedent exchange and whole-head order, not local role permutations. Prior K sweeps use different source.','heads':out,'no_source_or_native_candidate_generated':True}
(H/'head-role-manifest.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k]for k in ['status','source_sha256','variant_count_including_per_head_identity','nonidentity_coordinate_variants']}))
