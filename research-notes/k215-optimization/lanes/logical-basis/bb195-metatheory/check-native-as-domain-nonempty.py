"""Compact replay through the existing independently authored native reader."""
from pathlib import Path
from datetime import datetime,timezone
import ast,copy,json,hashlib
H=Path(__file__).resolve().parent
checkpath=H/'check-native-library-q218.py'
assert hashlib.sha256(checkpath.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
mod=ast.parse(checkpath.read_text());prefix=[]
for s in mod.body:
    if isinstance(s,ast.Assign) and isinstance(s.targets[0],ast.Tuple): break
    prefix.append(s)
env={'__file__':str(checkpath)}
exec(compile(ast.Module(body=prefix,type_ignores=[]),str(checkpath),'exec'),env)
replay=env['ns']['replay']
p=H/'native-as-domain-nonempty-certificate.json';raw=p.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='8bebd7a3e8f9246074688ecec2c35e646d119305b8bebc2dd53d8775128753e2'
c=json.loads(raw);parent=json.loads((H/'native-r-only-library-q218.json').read_text())
assert c['templates'][:95]==parent['templates'] and c['terms'][:len(parent['terms'])]==parent['terms']

def canonical(ts,i):
    q=ts[i]
    return tuple(q) if q[0] in ('NUM','VAR') else (q[0],canonical(ts,q[1]),canonical(ts,q[2]))
def endpoint_check(c):
    t=c['terms'];s={q['name']:q for q in c['templates']};a=('VAR','asDomain','a');x=('VAR','asDomain','x');u=('VAR','asDomain','u');f=('NUM',1)
    I=lambda a,b:('I',a,b);Q=lambda x,a:('Q',x,a);R=lambda a,b:('R',a,b);E=lambda a,b:('E',a,b);N=lambda a:I(a,f);Ex=lambda x,a:N(Q(x,N(a)))
    domain=Q(u,I(R(a,u),R(x,u)))
    assert canonical(t,s['asDomainContainsParameter']['output'])==Q(u,I(R(a,u),R(a,u)))
    assert canonical(t,s['asDomainEqualityWitnessTransport']['output'])==I(E(a,x),domain)
    assert canonical(t,s['asDomainNonempty']['output'])==Ex(x,domain)
    assert c['roots']==['asDomainContainsParameter','asDomainEqualityWitnessTransport','asDomainNonempty']
    assert c['source_pin']==parent['source_pin']
    assert not any(r['rule'] in ('HYP','GATE') for q in c['templates'] for r in q['proof'])
    return replay(c)
proved,sizes,depths,counts=endpoint_check(c)
neg=[]
for mode in ['missing_u_a','wrong_h3_order','wrong_h5','wrong_gen','wrong_endpoint']:
    d=copy.deepcopy(c);s=d['templates'][-1]
    if mode=='missing_u_a': s['disequalities']=s['disequalities'][1:]
    elif mode=='wrong_h3_order':
        r=next(r for r in s['proof'] if r['rule']=='H3');r['args'][1],r['args'][2]=r['args'][2],r['args'][1]
    elif mode=='wrong_h5':
        r=next(r for r in s['proof'] if r['rule']=='H5');r['args'].reverse()
    elif mode=='wrong_gen':
        r=next(r for r in s['proof'] if r['rule']=='GEN');r['args'][0]=s['parameters'][0]
    else:s['output']=d['templates'][-2]['output']
    try:endpoint_check(d)
    except (AssertionError,KeyError,IndexError):neg.append(mode)
    else:raise AssertionError(('bad certificate accepted',mode))
report={'utc':datetime.now(timezone.utc).isoformat(),'status':'COMPACT_NATIVE_REPLAY_PASS',
 'certificate_sha256':hashlib.sha256(raw).hexdigest(),'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
 'templates':len(c['templates']),'roots':{n:{'tree_nodes':sizes[n],'dependency_depth':depths[n]} for n in c['roots']},
 'negatives_rejected':neg,'source_pin':c['source_pin'],'scope':'AS-domain prerequisite only; no arithmetic delta_Q or kernel closure'}
p=H/'native-as-domain-nonempty-check.json';assert not p.exists();p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
