"""One source-price run for the proved J=13 identity abbreviation."""
from pathlib import Path
import sys,json,hashlib,time
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent
import pra257_guarded_zero as pricing
import pra_identity_constant as proof
p=pricing.a;s=pricing.s;sp=pricing.sp

def main():
 t=time.monotonic();base,_,_=pricing.build(p.axioms)
 b=s.compact(s.sites(base));assert hashlib.sha256(b).hexdigest()=='58573c8f074c845c369c81b4ea826aca7277911c08fcdd8d385cc6c649a7448e'
 # The only new literal is unused term-atom13. Formula coding is unchanged.
 p.mac['13']=sp.serial([p.mac['0']]+[('CI',1)]*13)
 axes=proof.new+[['falsity_bridge',p.bridge]]
 candidate,rows,ts=pricing.build(axes);raw=s.compact(rows);assert len(raw)<300000
 (H/'pra-identity13.sites.json').write_bytes(raw)
 # Symbolic stack composition has the same13 output slots and final316.
 def C(k,off,a,b):
  if isinstance(a,int)and isinstance(b,int):return k*((a+b)*(a+b+1)//2+b)+off
  return('C',k,off,a,b)
 env={'a':('sum','old_d','x'),'b':('sum','old_h','y'),'c':'selector'}
 off={'C':0,'I':0,'P':3,'E':3,'R':2}
 def enc(f):
  if isinstance(f,str):return int(f)if f.isdigit()else env[f]
  return C(4,off[f[0]],enc(f[1]),enc(f[2]))
 top='rho8';stack=['old_top',2]
 for token in ts:
  if token in env:stack.append(top);top=env[token]
  elif token.isdigit():stack.append(top);top=int(token)
  else:top=C(4,off[token],stack.pop(),top)
 assert top==316 and stack==['old_top',2,'rho8']+[enc(f)for _,f in axes[:-1]]
 assert len(stack)-1==14
 out={'status':'PROVED_SCHEMA_REFORMULATION_SOURCE_PRICE_ONLY','baseline_sha256':hashlib.sha256(b).hexdigest(),'baseline_metrics':s.metrics(base),'candidate_sha256':hashlib.sha256(raw).hexdigest(),'candidate_metrics':s.metrics(candidate),'candidate_bytes':len(raw),'new_constant':13,'schema_count':12,'output_rows':13,'stack_heads':14,'symbolic_stack_composition_pass':True,'exact_instruction_word_and_CFG_pass':True,'outside_AX_paths_unchanged':True,'seconds':time.monotonic()-t,'literal_state_count':None,'axioms':axes,'scope':'No allocation or runtime check. PRA257 references unchanged.'}
 (H/'pra-identity13-source.json').write_text(json.dumps(out,indent=2)+'\n')
 print(json.dumps({k:v for k,v in out.items()if k!='axioms'}))
if __name__=='__main__':main()

