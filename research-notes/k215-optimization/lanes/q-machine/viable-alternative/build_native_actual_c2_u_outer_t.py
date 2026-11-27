"""Bounded four outer relation-binder alpha conversions, retaining exact old P."""
from pathlib import Path
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent;seed=H/'build_native_actual_c2_u_output_app.py'
assert hashlib.sha256(seed.read_bytes()).hexdigest()=='36d861688dfbb79dbc1dce25c95ae5081e603d791bb17da829d963d0ea9c7bf7'
body=[]
for st in ast.parse(seed.read_text()).body:
 if isinstance(st,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='source'for t in st.targets):break
 body.append(st)
exec(compile(ast.Module(body=body,type_ignores=[]),str(seed),'exec'),globals())
def T(k,*a):
 z=(k,*a)
 if z not in ix:
  assert len(terms)<50000,'term cap50000';ix[z]=len(terms);terms.append(list(z))
 return ix[z]
old=load('old');A=parse(old,18676);cur=A
@lru_cache(None)
def binder_count(a,x):
 if a[0]in('F','R'):return 0
 if a[0]=='I':return binder_count(a[1],x)+binder_count(a[2],x)
 return (a[1]==x)+binder_count(a[2],x)
def replace_one(a,x,y):
 if a[0]in('F','R'):return a
 if a[0]=='I':return ('I',replace_one(a[1],x,y),replace_one(a[2],x,y))
 z,b=a[1:]
 if z==x:
  assert y not in fv(b)-{x};return('Q',y,subst(b,x,y))
 return('Q',z,replace_one(b,x,y))
sp=H/'native-old-u-s-outer-alpha-certificate.json';assert hashlib.sha256(sp.read_bytes()).hexdigest()=='e54ad302713aedd862df1ddcc2e6a34365724cf6b129d495fab1f8bee7e31b1c'
srcs=json.loads(sp.read_text());expected=replace_one(replace_one(A,40,24),41,25);A=parse(srcs,srcs['definitions']['outer_aligned_old_U']);assert A==expected;cur=A
start=time.monotonic();steps=Counter();stages=[];chain=None
try:
 for x,y in [(42,26),(43,27)]:
  assert binder_count(cur,x)==1,(x,binder_count(cur,x));nxt=replace_one(cur,x,y);assert fv(cur)==fv(nxt)=={1,22}
  f,r=align(cur,nxt);assert nodes[f][2]==I(enc(cur),enc(nxt));chain=f if chain is None else compose(chain,f)
  stages.append({'old_binder':x,'new_binder':y,'input':enc(cur),'output':enc(nxt),'nodes':len(nodes),'terms':len(terms),'guards':len(required(f))});cur=nxt
 added=[export('sAlignedOldU22ToOuterAlignedOldU22',(),chain,[list(p)for p in sorted(required(chain))])]
 cert={**base,'format':'native-old-u-t-outer-alpha-v1','templates':prefix['templates']+added,'roots':[s['name']for s in added],
  'definitions':{'s_aligned_old_U':enc(A),'outer_aligned_old_U':enc(cur)},'stages':stages,'parent_certificate_sha256':INPUTS['parent'][1],'old_witness_sha256':INPUTS['old'][1],
  'meaning':'Closed native forward theorem from exact S-aligned old U, paying T42/43 to26/27 alpha while retaining exactly capture-safe renamed old P. Member6/7 and old local layouts remain; no U-to-actual-U, deeper P, or new substitution rule.'}
 p=INPUTS['reader'][0];rb=[]
 for st in ast.parse(p.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  rb.append(st)
 env={'__file__':str(p)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(p),'exec'),env)
 done,sizes,depths,counts=env['ns']['replay'](cert)
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*1048576,('artifact cap',len(raw));assert time.monotonic()-start<25
 with(H/'native-old-u-t-outer-alpha-certificate.json').open('xb')as f:f.write(raw)
 report={'status':'NATIVE_REPLAY_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'root_rows':len(added[0]['proof']),'guards':len(added[0]['disequalities']),'tree_nodes':sizes[added[0]['name']],'tree_depth':depths[added[0]['name']]}
except(AssertionError,RecursionError)as e:
 report={'status':'BOUNDED_STOP_NO_T_OUTER_U_CERTIFICATE','exception':type(e).__name__,'error':str(e)}
report.update({'utc':datetime.now(timezone.utc).isoformat(),'seconds':time.monotonic()-start,'nodes':len(nodes),'terms':len(terms),'stages_completed':stages,'align_steps':dict(steps),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()})
with(H/'native-old-u-t-outer-alpha-generation.json').open('x',encoding='utf-8')as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
