"""Read-only lexical frontier for C1 U; no native proof generation or replay."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
from datetime import datetime, timezone
import hashlib,json,time
H=Path(__file__).resolve().parent; W=H.parents[2]; E=W/'lanes/equality-seed/full-q-n-calculus'; K=W/'lanes/k-schema/viable-alternative'; start=time.monotonic()
p=H/'check-whole-u-specialization22-to27-supplier-independent.py'; assert hashlib.sha256(p.read_bytes()).hexdigest()=='613c098a8855700ae346d65222e098b9c454f46f7e19e265d8a91e515275b8a7'
e={'__file__':str(p)}; marker="\nEQ=mk('E',N(27),N(22));expected="; text=p.read_text(encoding='utf-8-sig'); assert text.count(marker)==1; exec(compile(text.split(marker)[0],str(p),'exec'),e)
ts=e['ts']; mk=e['mk']; N=e['N']; I=e['I']; Q=e['Q']; F=e['F']; fv=e['fv']; labs=e['labs']; sub=e['sub']; it=e['it']; load=e['load']; imp=e['imp']; both=e['both']; ex=e['ex']; ad=e['ad']
c1pin='4ff4d4064fb41f21e6b4ca360881751c964aeec0e96ad37a9a7103c3f57c3c86'; c1=load(K/'native-c1-whole-witness-coordinate-certificate.json',c1pin)
old1=it(c1,18676); old27,can27=imp(e['B']); target=it(e['X'],9325)
# Recover canonical U9325 through the actual C1 composition witness.
j=it(e['X'],e['X']['roots']['X0Composition_X17'])
for z in (19,20,21,22,23,24,25,26):
 _,j=ad(j,z)
 if z in (20,22):
  for _ in range(4): _,j=imp(j)
 elif z in (24,26):
  for _ in range(3): _,j=imp(j)
_,j=imp(j)
_,j=both(ex(j,27)); _,j=both(ex(j,28)); _,j=both(j); _,j=both(j); recovered,_=both(j)
assert recovered==target
@lru_cache(None)
def audit_sub(j,x,y):
 if x==y or x not in fv(j):return j,frozenset()
 t=ts[j]
 if t[0]=='R':return mk('R',*(N(y)if ts[v]==('NUM',x)else v for v in t[1:])),frozenset()
 if t[0]=='I':
  a,ca=audit_sub(t[1],x,y); b,cb=audit_sub(t[2],x,y); return I(a,b),ca|cb
 assert t[0]=='Q'; z=ts[t[1]][1]; body=t[2]; caps=frozenset()
 if z==x:return j,caps
 if z==y:
  fresh=1+max(labs(body)|{x,y}); body,cs=audit_sub(body,z,fresh); caps=cs|{(j,x,y,z,fresh)};z=fresh
 out,cs=audit_sub(body,x,y);return Q(z,out),caps|cs
for a,x,y in((e['A'],22,27),(ts[can27][2],24,29)):
 out,cs=audit_sub(a,x,y);assert out==sub(a,x,y)
first=load(E/'native-canonical-u-outer24-to29-linked-certificate.json','1fcfc2ada557f5d56bec1204ce456082670a190e44a27f5f0119ec37d6952591')
intermediate=it(first,first['definitions']['Outer29IntermediateU']);assert intermediate==Q(29,sub(ts[can27][2],24,29))
# Source-only completion of the remaining three outer binder changes.
secondbody=ts[intermediate][2]; d29,q25=imp(secondbody); assert ts[q25][:2]==('Q',N(25))
b30,c30=audit_sub(ts[q25][2],25,30); after30=Q(29,I(d29,Q(30,b30)))
def output_data(u):
 z=ts[ts[u][1]][1]; dS,j=ad(u,z); s=ts[ts[j][1]][1]; dsS,j=ad(j,s); wS,j=imp(j); pS,exT=imp(j)
 assert ts[exT][0]=='I';q=ts[exT][1];zT=ts[ts[q][1]][1];dT,exK=both(ex(exT,zT));qk=ts[exK][1];sT=ts[ts[qk][1]][1];dsT,j=both(ex(exK,sT));wT,j=both(j);pT,un=both(j)
 return {'binders':[z,s,zT,sT],'fields':[dS,dsS,wS,pS,dT,dsT,wT,pT,un],'output':exT}
d30=output_data(after30); assert d30['binders']==[29,30,26,4097]
# Change the two existential binders through their encoded Q nodes.
def ex_alpha(a,new):
 q,f=imp(a);assert f==F and ts[q][0]=='Q';z=ts[ts[q][1]][1];body=ts[q][2];out,c=audit_sub(body,z,new);return I(Q(new,out),F),c
ex31,c31=ex_alpha(d30['output'],31)
d31,k=both(ex(ex31,31));ex32,c32=ex_alpha(k,32)
# Explicit And/Ex constructors avoid assuming a new logic rule.
And=lambda a,b:I(I(a,I(b,F)),F)
Ex=lambda z,a:I(Q(z,I(a,F)),F)
newoutput=Ex(31,And(d31,ex32))
f=d30['fields']; aligned=Q(29,I(f[0],Q(30,I(f[1],I(f[2],I(f[3],newoutput))))))
actual=output_data(target);old=output_data(aligned);assert old['binders']==actual['binders']==[29,30,31,32]
assert fv(old1)==fv(old27)==fv(can27)==fv(target)==fv(aligned)=={1,27}
def summarize(caps):
 return [{'substitution':[x,y],'captured_binder':z,'fresh':w,'unique_syntax_sites':n}for(x,y,z,w),n in sorted(Counter(v[1:]for v in caps).items())]
def alpha_front(a,b):
 steps=[];caps=set();seen=set()
 def go(a,b,path):
  assert time.monotonic()-start<25
  if a==b or(a,b)in seen:return
  seen.add((a,b));s,t=ts[a],ts[b];assert s[0]==t[0],(path,s,t)
  if s[0]=='I':go(t[1],s[1],path+'/antecedent-reverse');go(s[2],t[2],path+'/consequent');return
  assert s[0]=='Q',(path,s,t)
  x,y=ts[s[1]][1],ts[t[1]][1];body=s[2]
  if x!=y:
   assert y not in fv(a),(path,x,y,sorted(fv(a)))
   body,c=audit_sub(body,x,y);caps.update(c);steps.append((path,x,y))
  go(body,t[2],path+'/body')
 go(a,b,'root')
 return {'literal_equal':a==b,'free_labels':sorted(fv(a)),'unique_comparison_pairs':len(seen),'changed_binder_sites':len(steps),'binder_pairs':[{'from':x,'to':y,'sites':n}for(x,y),n in sorted(Counter((x,y)for _,x,y in steps).items())],'capture_events':summarize(caps)}
fieldnames=['D_input','D_input_support','Well_input','P_input','D_output','D_output_support','Well_output','P_output','Union']
fields=[]
assert all(it(e['X'],k)==v for k,v in zip([723,728,3209,8084,1006,1011,4246,9292,9301],actual['fields']))
for i,name in enumerate(fieldnames):
 a,b=(actual['fields'][i],old['fields'][i])if i<4 else(old['fields'][i],actual['fields'][i]);r=alpha_front(a,b);r.update({'name':name,'direction':'actual_to_aligned'if i<4 else'aligned_to_actual','canonical_source_id':[723,728,3209,8084,1006,1011,4246,9292,9301][i]});fields.append(r)
oldfields1=output_data(old1); oldfields27=output_data(old27); assert oldfields1['binders']==oldfields27['binders']==[40,41,42,43]
oldfield_summary=[]
for i,name in enumerate(fieldnames):
 a,b=(oldfields27['fields'][i],oldfields1['fields'][i])if i<4 else(oldfields1['fields'][i],oldfields27['fields'][i]); r=alpha_front(a,b); r.update({'name':name,'direction':'specialized_C2_to_C1'if i<4 else'C1_to_specialized_C2'});oldfield_summary.append(r)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'READ_ONLY_EXACT_C1_U_ASSEMBLY_FRONTIER_NOT_PROOF','source_pins':{'x0':e['XP'],'c1_witness':c1pin,'specialization':e['LINKPIN'],'first_alpha':'1fcfc2ada557f5d56bec1204ce456082670a190e44a27f5f0119ec37d6952591'},'old_side':alpha_front(old1,old27),'old_side_fields':oldfield_summary,'canonical_remaining_outer':{'support25_to30':summarize(c30),'output26_to31':summarize(c31),'output_support4097_to32':summarize(c32)},'canonical_aligned_fields':fields,'shared_terms':len(ts),'seconds':time.monotonic()-start,'scope':'Source-only finite syntactic alignment inventory. No native proof is emitted, reused by alpha equivalence, or claimed completed.'}
raw=(json.dumps(report,indent=2)+'\n').encode();assert len(raw)<3*1048576;assert time.monotonic()-start<25
(H/'c1-u-remaining-assembly-source-inspection.json').write_bytes(raw)
print(json.dumps({'seconds':report['seconds'],'terms':report['shared_terms'],'old_fields':[{'name':r['name'],'equal':r['literal_equal'],'binders':r['changed_binder_sites'],'captures':r['capture_events']}for r in oldfield_summary]},indent=2))


