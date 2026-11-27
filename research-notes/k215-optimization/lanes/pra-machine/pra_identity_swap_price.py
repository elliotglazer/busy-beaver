"""One authorized J/S atom-code swap, with the contradiction bridge updated."""
from pathlib import Path
from collections import Counter
import sys,json,hashlib,time
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent
import pra257_guarded_zero as pricing
import pra_identity_constant as proof
p=pricing.a;s=pricing.s;sp=pricing.sp

def swap(x):
 if isinstance(x,str):return {'1':'13','13':'1'}.get(x,x)
 if isinstance(x,(tuple,list)):return tuple(swap(y)for y in x)
 return x

def main():
 t=time.monotonic();data=json.loads((H/'pra-identity-constant-proof.json').read_text())
 assert hashlib.sha256((H/'pra-identity-constant-proof.json').read_bytes()).hexdigest()=='3ea6f33c8829a0267972250fe289fc4a75c31caf8916789c06a27d2658f976e7'
 rows=[(swap(f),r,swap(ds))for f,r,ds in data['proof']]
 new=[(name,swap(f))for name,f in proof.new];old=[(name,swap(f))for name,f in proof.old]
 f=old[11][1];proof.verify(rows,new,{f[1],f[2][1]})
 assert rows[data['report']['endpoints']['J_equals_old_identity']][0]==proof.E('1',proof.ID)
 cert=(json.dumps({'schemas':new,'proof':rows,'endpoints':data['report']['endpoints']},separators=(',',':'))+'\n').encode()
 (H/'pra-identity1-successor13-proof.json').write_bytes(cert)
 target=('E','0','13');bridge=('I',target,'1');axes=new+[['falsity_bridge',bridge]]
 assert p.enc(target,{},True)==419 and p.enc(bridge,{},True)==353644
 oldcounts=Counter(t for _,f in proof.new+[['falsity_bridge',p.bridge]]for t in p.tokens(f))
 counts=Counter(t for _,f in axes for t in p.tokens(f))
 assert counts==oldcounts
 base,_,_=pricing.build(p.axioms);rawbase=s.compact(s.sites(base))
 assert hashlib.sha256(rawbase).hexdigest()=='58573c8f074c845c369c81b4ea826aca7277911c08fcdd8d385cc6c649a7448e'
 p.mac['13']=sp.serial([p.mac['0']]+[('CI',1)]*13)
 candidate,r,ts=pricing.build(axes);raw=s.compact(r);assert len(raw)<300000
 (H/'pra-identity1-successor13.sites.json').write_bytes(raw)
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
 assert top==353644 and stack==['old_top',2,'rho8']+[enc(f)for _,f in axes[:-1]]
 assert len(stack)-1==14
 out={'status':'AUTHORIZED_SINGLE_CODE_SWAP_SOURCE_CHECK','baseline_metrics':s.metrics(base),'candidate_metrics':s.metrics(candidate),'candidate_sha256':hashlib.sha256(raw).hexdigest(),'candidate_bytes':len(raw),'identity_atom':1,'successor_atom':13,'equality_target':419,'native_halt_atom':1,'bridge':353644,'unchanged_token_counts':dict(counts),'renamed_adapter_rows':len(rows),'adapter_sha256':hashlib.sha256(cert).hexdigest(),'exact_source_CFG_and_stack_pass':True,'literal_state_count':None,'seconds':time.monotonic()-t,'scope':'One authorized code swap. No allocation or literal runtime checked. PRA257 unchanged.'}
 (H/'pra-identity1-successor13-source.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
if __name__=='__main__':main()
