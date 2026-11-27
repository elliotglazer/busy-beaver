"""Two exact C3 output-domain CALLs from the accepted domain schema."""
from pathlib import Path
from functools import lru_cache
from datetime import datetime,timezone
import hashlib,json,copy,time
H=Path(__file__).resolve().parent;W=H.parents[2];QM=W/'lanes/q-machine/viable-alternative';START=time.monotonic()
p=H/'check_native_c3_output_well.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='791b670ae7035adc8afa8710df2a4654c75fe26a2d466df64a30e3eb9b4cbfd1'
e={'__file__':str(p)};exec(compile(p.read_text(encoding='utf-8-sig').split('def check(c):')[0],str(p),'exec'),e)
X=e['X'];O=e['O'];XP=e['XP'];WP=e['WP'];load=e['load'];replay=e['replay'];od23=e['od23'];od24=e['od24'];nd23=e['nd23'];nd24=e['nd24']
DP='c4fbb57fa9b71ffa67c8c3b942244719b98b399e94402b8232c924db84950089';P=load(QM/'native-domain-probe-schema-certificate.json',DP);done,sz,depth,cnt=replay(P);schema=done['domainProbe2ToFresh'];assert not schema['guards']and len(schema['parameters'])==2
terms=[];index={}
def mk(k,*a):
 t=(k,*a)
 if t not in index:assert len(terms)<50000;index[t]=len(terms);terms.append(list(t))
 return index[t]
def im(c,j,bd=None):
 bd=bd or{}
 @lru_cache(None)
 def go(i):
  if i in bd:return bd[i]
  t=c['terms'][i];return mk(*t)if t[0]=='NUM'else mk(t[0],go(t[1]),go(t[2]))
 return go(j)
N=lambda n:mk('NUM',n);I=lambda a,b:mk('I',a,b);R=lambda a,b:mk('R',N(a),N(b));D=lambda r,k:mk('Q',N(k),I(R(1,k),R(r,k)))
SPECS=[('output_graph23',23,24,im(O,od23),im(X,nd23)),('output_support24',24,25,im(O,od24),im(X,nd24))]
for _,r,k,a,b in SPECS:assert a==D(r,2)and b==D(r,k)
def call(args):
 assert len(args)==2;bd=dict(zip(schema['parameters'],args));guards=[]
 for a,b in schema['disequalities']:
  a,b=terms[im(P,a,bd)],terms[im(P,b,bd)];assert a[0]==b[0]=='NUM'and a[1]!=b[1];guards.append([a[1],b[1]])
 return im(P,schema['output'],bd),guards
proofs=[];guard_instances=[]
for name,row,probe,a,b in SPECS:
 args=[N(row),N(probe)];f,g=call(args);assert f==I(a,b);proofs.append({'name':name,'source':a,'target':b,'proof':[{'rule':'CALL','parent':'domain','export':'domainProbe2ToFresh','args':args,'formula':f}],'endpoint':0,'output':f});guard_instances.append({'row':row,'probe':probe,'guards':g})
cert={'format':'concrete-c3-output-domain-arrows-v1','parent_pins':{'domain':DP},'parent_paths':{'domain':'lanes/q-machine/viable-alternative/native-domain-probe-schema-certificate.json'},'source_witness_sha256':WP,'full_x0_sha256':XP,'terms':terms,'proofs':proofs,'meaning':'Exact old output D2(23)->canonical D24(23) and D2(24)->canonical D25(24), preserving same graph23/support24. Actual generic native parent replayed; no new domain proof or whole C3 claim.'}
def check(c):
 assert c['parent_pins']=={'domain':DP}and c['parent_paths']==cert['parent_paths']and c['source_witness_sha256']==WP and c['full_x0_sha256']==XP and c['terms']==terms and len(c['proofs'])==2
 for p,spec in zip(c['proofs'],SPECS):
  name,row,probe,a,b=spec;assert p['name']==name and p['source']==a and p['target']==b and p['endpoint']==0 and len(p['proof'])==1
  r=p['proof'][0];assert(r['rule'],r['parent'],r['export'])==('CALL','domain','domainProbe2ToFresh')and r['args']==[N(row),N(probe)]
  f,g=call(r['args']);assert r['formula']==p['output']==f==I(a,b)
check(cert);negative=[]
def bad(name,edit):
 c=copy.deepcopy(cert);edit(c)
 try:check(c)
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append(name)
 else:raise AssertionError(name)
for j in(0,1):
 bad('wrong witness '+str(j),lambda c,j=j:c['proofs'][j]['proof'][0]['args'].__setitem__(0,N(99)))
 bad('wrong probe '+str(j),lambda c,j=j:c['proofs'][j]['proof'][0]['args'].__setitem__(1,N(99)))
 bad('bare output '+str(j),lambda c,j=j:c['proofs'][j].__setitem__('output',c['proofs'][j]['target']))
bad('missing actual parent',lambda c:c['parent_pins'].__setitem__('domain','0'*64))
bad('receipt import',lambda c:c['proofs'][0]['proof'][0].__setitem__('export','review_pass'))
bad('open hypothesis',lambda c:c['proofs'][0]['proof'][0].__setitem__('rule','HYP'))
for row,probe in((2,24),(23,2),(23,23),(24,1),(24,24)):
 try:call([N(row),N(probe)])
 except(AssertionError,KeyError,IndexError,ValueError,TypeError):negative.append('false schema guard '+str((row,probe)))
 else:raise AssertionError((row,probe))
# Negative probes may intern additional harmless numerals; they are preserved consistently.
check(cert);raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20 and time.monotonic()-START<25
out=H/'native-c3-output-domain-arrows-certificate.json';assert not out.exists();out.write_bytes(raw)
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'C3_OUTPUT_DOMAIN_NATIVE_CALLS_PASS_PENDING_INDEPENDENT_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'parent_sha256':DP,'parent_templates':len(done),'rows':2,'bytes':len(raw),'guard_instances':guard_instances,'negative_controls':negative,'seconds':time.monotonic()-START,'source_fields':{'old':[od23,od24],'canonical':[nd23,nd24]},'scope':'Two same-witness domain arrows only; Well/P/U/graphs/C3 separate.'}
out=H/'native-c3-output-domain-arrows-check.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
