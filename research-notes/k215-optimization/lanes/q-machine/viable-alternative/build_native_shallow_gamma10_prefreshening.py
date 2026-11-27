"""Bounded isolated paid freshening of the old Gamma10 capture binder."""
from pathlib import Path
import ast,copy,json,hashlib,time
H=Path(__file__).resolve().parent;p=H/'build_native_u_ps_gamma4_reverse.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='196057688cf34a478e646c1e8eec00665d31eda2c0d2ae9effcc4c831f0641af'
s=p.read_text();exec(compile(s[:s.index('ELANE=')],str(p),'exec'),globals())
old=load('old');a=parse(old,7354);before=parse(old,7355);assert before==('Q',24,a);assert 101 not in labs(a)and 17 in fv(a)
after=('Q',101,subst(a,24,101));assert fv(before)==fv(after)=={1,17};start=time.monotonic()
try:
 fwd,rev=Alpha(a,24,101);assert nodes[fwd][2]==I(enc(before),enc(after))
 sc=export('oldGamma10FreshenBinder24To101',(),fwd,[list(x)for x in sorted(required(fwd))]);assert all(terms[u][0]==terms[v][0]=='NUM'and terms[u][1]!=terms[v][1]for u,v in sc['disequalities'])
 cert={**base,'format':'native-shallow-gamma10-prefreshening-v1','templates':prefix['templates']+[sc],'roots':[sc['name']],'parent_certificate_sha256':INPUTS['parent'][1],'whole_witness_sha256':INPUTS['old'][1],'old_source_clause':7355,'old_source_body':7354,'old_binder':24,'fresh_binder':101,'definitions':{'OldGamma10':enc(before),'PreFreshenedGamma10':enc(after)},'meaning':'Paid isolated old Gamma10 bound24->101 freshening at unchanged free17. Does not substitute free17->24 or supply whole P0/outer P alpha.'}
 rp=INPUTS['reader'][0];rb=[]
 for st in ast.parse(rp.read_text()).body:
  if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
  rb.append(st)
 env={'__file__':str(rp)};exec(compile(ast.Module(body=rb,type_ignores=[]),str(rp),'exec'),env);replay=env['ns']['replay'];done,sizes,depths,counts=replay(cert)
 raw=(json.dumps(cert,separators=(',',':'))+'\n').encode();assert len(raw)<3*2**20,('artifact cap',len(raw))
 negative=[]
 for mode in('wrong_endpoint','HYP','self_MP','first_guard','last_guard'):
  c=copy.deepcopy(cert);z=c['templates'][-1]
  if mode=='wrong_endpoint':z['output']=F
  elif mode=='HYP':z['proof'][0]['rule']='HYP'
  elif mode=='self_MP':
   j,r=next((j,r)for j,r in enumerate(z['proof'])if r['rule']=='MP');r['args'][0]=j
  elif mode=='first_guard':z['disequalities'].pop(0)
  else:z['disequalities'].pop()
  try:replay(c)
  except(AssertionError,IndexError,KeyError,ValueError):negative.append(mode)
  else:raise AssertionError(('accepted negative',mode))
 assert time.monotonic()-start<25
 with(H/'native-shallow-gamma10-prefreshening-certificate.json').open('xb')as out:out.write(raw)
 report={'status':'ISOLATED_GAMMA10_PREFRESHENING_NATIVE_PASS_PENDING_REVIEW','certificate_sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'templates':len(done),'root_rows':len(sc['proof']),'root_guards':len(sc['disequalities']),'negative_controls':negative,'tree_nodes':sizes[sc['name']],'tree_depth':depths[sc['name']]}
except(AssertionError,RecursionError)as ex:
 report={'status':'BOUNDED_STOP_NO_PREFRESHENING_CERTIFICATE','error':str(ex),'error_type':type(ex).__name__}
report.update({'seconds':time.monotonic()-start,'terms':len(terms),'nodes':len(nodes),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Only old Gamma10 root-bound24 to101 at fixed free17. No free renaming or whole P result.'})
with(H/'native-shallow-gamma10-prefreshening-check.json').open('x',encoding='utf-8')as out:out.write(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
