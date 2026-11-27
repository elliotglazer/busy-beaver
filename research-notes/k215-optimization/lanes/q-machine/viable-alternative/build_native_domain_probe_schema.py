"""Explicitly replayed native domain-probe schema and exact C2 instances."""
from pathlib import Path
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent;seed=H/'build_native_actual_c2_u_output_app.py'
assert hashlib.sha256(seed.read_bytes()).hexdigest()=='36d861688dfbb79dbc1dce25c95ae5081e603d791bb17da829d963d0ea9c7bf7'
body=[]
for st in ast.parse(seed.read_text()).body:
 if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='source'for t in st.targets):break
 body.append(st)
exec(compile(ast.Module(body=body,type_ignores=[]),str(seed),'exec'),globals())
P='3616f0eacb87e4f1261621014cd2fd47f825f99a93a7cf698bfa063a97e99c36';p=M/'native-r-only-library-q218.json';assert hashlib.sha256(p.read_bytes()).hexdigest()==P
base=json.loads(p.read_text());prefix=copy.deepcopy(base);terms=base['terms'];ix={tuple(t):i for i,t in enumerate(terms)};schemas={s['name']:s for s in base['templates']};nodes=[];ni={};hypid=0
assert not any(t in(['NUM',24],['NUM',25])for t in prefix['terms'])
start=time.monotonic();a=('I',('R',1,2),('R',24,2));f,r=Alpha(a,2,25);A=Q(numeral(2),enc(a));B=Q(numeral(25),enc(subst(a,2,25)))
assert nodes[f][2]==I(A,B)and nodes[r][2]==I(B,A)
literal=[export('literalDomainForward',(),f,[list(x)for x in sorted(required(f))]),export('literalDomainReverse',(),r,[list(x)for x in sorted(required(r))])]
x=T('VAR','domainProbe','row');k=T('VAR','domainProbe','fresh')
@lru_cache(None)
def generalized(j):
 t=terms[j]
 if t==['NUM',24]:return x
 if t==['NUM',25]:return k
 if t[0]in('I','Q','R','E'):return T(t[0],generalized(t[1]),generalized(t[2]))
 return j
added=[]
for sc,name in zip(literal,['domainProbe2ToFresh','domainFreshToProbe2']):
 z=copy.deepcopy(sc);z['name']=name;z['parameters']=[x,k];z['output']=generalized(sc['output'])
 for key in('guards','disequalities'):z[key]=[[generalized(i)for i in pair]for pair in sc[key]]
 for row in z['proof']:
  row['formula']=generalized(row['formula']);aa=row['args'];rule=row['rule']
  if rule=='CALL':row['args']=[aa[0],[generalized(i)for i in aa[1]],aa[2]]
  elif rule=='MP':pass
  elif rule=='GEN':row['args']=[generalized(aa[0]),aa[1]]
  elif rule=='R8':row['args']=[*[generalized(i)for i in aa[:4]],aa[4]]
  else:row['args']=[generalized(i)for i in aa]
 added.append(z);schemas[name]=z
assert added[0]['output']==I(Q(numeral(2),I(R(numeral(1),numeral(2)),R(x,numeral(2)))),Q(k,I(R(numeral(1),k),R(x,k))))
instances=[]
for row in range(24,32):
 for name,suffix in [('domainProbe2ToFresh','toActual'),('domainFreshToProbe2','toFixed')]:
  pr=call(name,numeral(row),numeral(row+1));sc=export('domain'+str(row)+'_'+suffix,(),pr,[list(t)for t in sorted(required(pr))]);instances.append(sc)
  assert all(terms[a][0]==terms[b][0]=='NUM'and terms[a][1]!=terms[b][1]for a,b in sc['disequalities'])
source=load('source');outsrc=H/'native-old-u-four-outer-linked-certificate.json';assert hashlib.sha256(outsrc.read_bytes()).hexdigest()=='d8c9ce30ee43a83a696dc645960584a84c5e8a29a5d1c0a3e751a51d1db8c535';outs=json.loads(outsrc.read_text())
for st in ast.parse(seed.read_text()).body:
 if isinstance(st,ast.FunctionDef)and st.name=='extract_u':exec(compile(ast.Module(body=[st],type_ignores=[]),str(seed),'exec'),globals())
newparts=extract_u(source,13199,[24,25,26,27,28,29]);oldparts=extract_u(outs,outs['definitions']['OuterAlignedOldU'],[24,25,26,27,6,7])
source_domains={}
for i,row in enumerate(range(24,28)):
 expectedold=('Q',2,('I',('R',1,2),('R',row,2)));expectednew=('Q',row+1,('I',('R',1,row+1),('R',row,row+1)))
 assert parse(outs,oldparts['domains'][i])==expectedold and parse(source,newparts['domains'][i])==expectednew
 source_domains[str(row)]={'old_outer_link_term':oldparts['domains'][i],'actual_U_source_term':newparts['domains'][i]}
# Exact source domains for rows28/29 are U's union-member guards.
for i,row in enumerate((28,29),4):
 assert parse(source,newparts['domains'][i])==('Q',row+1,('I',('R',1,row+1),('R',row,row+1)))
 source_domains[str(row)]={'actual_U_source_term':newparts['domains'][i]}
# Locate the full raw source formula identity for30/31 without assigning a P scope.
for row in(30,31):
 dom=('Q',row+1,('I',('R',1,row+1),('R',row,row+1))); matches=[]
 for j,t in enumerate(source['terms']):
  if t[0]=='Q'and source['terms'][t[1]]==['NUM',row+1] and parse(source,j)==dom:matches.append(j)
 assert len(matches)==1;source_domains[str(row)]={'actual_full_source_term':matches[0]}
cert={**base,'format':'native-domain-probe-schema-v1','templates':prefix['templates']+added+instances,'roots':[s['name']for s in added+instances],'parent_certificate_sha256':P,'definitions':{'row_parameter':x,'fresh_parameter':k,'DomainProbe2':generalized(A),'DomainFresh':generalized(B)},'source_domains':source_domains,'meaning':'Replayed native domain probe2/fresh binder conversion under explicit disequality guards, plus checked concrete rows24..31 with fresh=row+1. Does not replace P/Well/U or assume a general free-variable substitution rule.'}
p=INPUTS['reader'][0];rb=[]
for st in ast.parse(p.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 rb.append(st)
env={'__file__':str(p)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(p),'exec'),env);replay=env['ns']['replay'];done,sizes,depths,counts=replay(cert)
negative=[]
for mode in('schema_missing_guard','schema_undeclared_param','schema_stale_NUM','wrong_generic_GEN','bad_instance_guard','wrong_instance_actual','wrong_generic_endpoint','root_HYP'):
 bad=copy.deepcopy(cert);sc=bad['templates'][95]
 if mode=='schema_missing_guard':del sc['disequalities'][0]
 elif mode=='schema_undeclared_param':sc['parameters'].pop()
 elif mode=='schema_stale_NUM':
  rr=next(rr for rr in sc['proof']if rr['rule']=='GEN'and rr['args'][0]==k);rr['args'][0]=numeral(25)
 elif mode=='wrong_generic_GEN':next(rr for rr in sc['proof']if rr['rule']=='GEN')['args'][0]=x
 elif mode=='bad_instance_guard':del bad['templates'][97]['disequalities'][0]
 elif mode=='wrong_instance_actual':
  ar=bad['templates'][97]['proof'][0]['args'];ar[1]=list(ar[1]);ar[1][1]=numeral(24)
 elif mode=='wrong_generic_endpoint':sc['output']=cert['definitions']['DomainFresh']
 else:sc['proof'][0]['rule']='HYP'
 try:replay(bad)
 except(AssertionError,KeyError,IndexError):negative.append(mode)
 else:raise AssertionError(mode)
assert time.monotonic()-start<25
raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576
with(H/'native-domain-probe-schema-certificate.json').open('xb')as f:f.write(raw)
report={'status':'GENERIC_NATIVE_DOMAIN_AND_INSTANCES_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'terms':len(terms),'builder_nodes':len(nodes),'seconds':time.monotonic()-start,'generic_roots':{s['name']:{'rows':len(s['proof']),'guards':[[terms[a],terms[b]]for a,b in s['disequalities']],'tree_nodes':sizes[s['name']],'tree_depth':depths[s['name']]}for s in added},'concrete_instances':len(instances),'source_domains':source_domains,'negative_controls':negative,'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
with(H/'native-domain-probe-schema-check.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
