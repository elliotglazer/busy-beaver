"""Small fresh-label arithmetic family; formula constructors remain unchanged."""
import json,time,hashlib,sys
import price_adjunction as base
b=base.b;H=base.HERE
sys.path.insert(0,str(H.parent));import binary_parser_core as core
original_mac=dict(b.mac);inc=('CI',1);four=((inc,inc),(inc,inc));tail=(('CD',7),(four,('CC',2)))
assert b.pa.mac['I'][1][1]==tail

def scale_pair(k):
 body=inc if k==1 else (inc,inc)if k==2 else four
 return b.pa.mac['I'][0],(b.pa.mac['I'][1][0],(('CD',7),(body,('CC',2))))
def label_macro(k,offset):return b.sp.serial([scale_pair(k)]+[inc]*offset)
def pair(a,c):return(a+c)*(a+c+1)//2+c

def test_macro(m,k,offset):
 cases=0
 for a in range(5):
  for c in range(5):
   for rest in[0,3,9]:
    initial=[13,c,pair(a,rest),23,29,31,0,0,37]
    final,steps=core.execute(m,initial,100000)
    assert final==[13,k*pair(a,c)+offset,rest,23,29,31,0,0,37]
    cases+=1
 return cases
records=[]
for k,ou,ov in[(4,3,1),(2,2,1),(2,1,2),(1,2,1),(1,1,2)]:
 mac=dict(original_mac);mac['U']=label_macro(k,ou);mac['V']=label_macro(k,ov);b.mac=mac;base.word_dp.e.mac=mac
 cases=test_macro(mac['U'],k,ou)+test_macro(mac['V'],k,ov)
 u=('U','a','b');v=('V','a','b');X,Y,Z=b.R(u,v),b.R('a',v),b.E(v,'b')
 theory=b.Ex(u,b.Q(v,b.And(b.I(b.I(Y,Z),X),b.I(X,b.I(Y,Z)))))
 bundle=b.N(b.I(theory,b.I(b.eq_vac,b.N(b.mem_vac))))
 sym=b.I(b.E('a','b'),b.E('b','a'));tokens=[t for f in[sym,bundle]for t in b.pa.postfix(f)]
 emit=b.balanced([mac[t]for t in tokens]);tree=b.sp.apply_closed_splices(b.pa.tree,{(2258,3658):emit});start=time.monotonic()
 tree=base.word_dp.optimize(tree,2258,2258+b.sp.size(emit),tokens,width=1,zero_bound=6);rows=base.check(tree,tokens);raw=b.s.compact(rows);digest=hashlib.sha256(raw).hexdigest()
 name=f'q218-labels-{k}p-{ou}-{ov}.sites.json'
 if k==4:assert digest=='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
 else:(H/name).write_bytes(raw)
 r={'source':name,'source_sha256':digest,'factor':k,'witness_offset':ou,'member_offset':ov,'macro_cases':cases,'macro_metrics':{'U':b.s.metrics(mac['U']),'V':b.s.metrics(mac['V'])},'metrics':b.s.metrics(tree),'seconds':time.monotonic()-start,'formula':bundle,'status':'SOURCE_PRICE_ONLY','freshness':'P>=a,b and k>=1, distinct positive offsets ensure strict freshness and distinctness. Existing formula tags unchanged.','macro_proof':'Prefix of original I is unchanged. Its final loop only decrements r7 and increments r1 k times. Invariant r1+k*r7=k*initial_r7; termination r7=0; then fixed offset is added. All other registers untouched by edited tail.'}
 records.append(r);print(json.dumps({key:r[key]for key in['source','source_sha256','factor','witness_offset','member_offset','macro_cases','metrics','seconds']}),flush=True)
(H/'q218-cheap-labels-price.json').write_text(json.dumps(records,indent=2)+'\n')
