from pathlib import Path
from functools import lru_cache
import ast,copy,hashlib,json,time
from source import source,HERE,W,M,K
START=time.monotonic();defs,meta=source();p=HERE/'native-output-gamma2-outer-certificate.json';raw=p.read_bytes();c=json.loads(raw)
assert len(raw)<3*1048576 and len(c['terms'])<50000
par=json.loads((K/'native-neighborhood-probe-change-certificate.json').read_bytes())
assert c['templates'][:97]==par['templates']and c['terms'][:len(par['terms'])]==par['terms']
r=c['templates'][-1];assert r['name']=='outputPGamma2_outer'and not r['parameters']and not r['guards']
@lru_cache(None)
def term(j):
 t=c['terms'][j]
 if t[0]=='NUM':assert t[1]==1;return('F',)
 if t[0]in('R','E'):return(t[0],c['terms'][t[1]][1],c['terms'][t[2]][1])
 if t[0]=='I':return('I',term(t[1]),term(t[2]))
 assert t[0]=='Q';return('Q',c['terms'][t[1]][1],term(t[2]))
assert term(r['output'])==('I',defs['G1'],defs['G0'])
assert {k:term(v)for k,v in c['definitions'].items()}==defs
checker=M/'check-native-library-q218.py';body=[]
assert hashlib.sha256(checker.read_bytes()).hexdigest()=='b7b3c98b8c87cd5981e54bc103a64e9ac96430772d3e09fbfce0642d07c55750'
for st in ast.parse(checker.read_text()).body:
 if isinstance(st,ast.Assign)and isinstance(st.targets[0],ast.Tuple):break
 body.append(st)
e={'__file__':str(checker)};exec(compile(ast.Module(body=body,type_ignores=[]),str(checker),'exec'),e)
done,sz,dp,ct=e['ns']['replay'](c);assert len(done)==98 and not ct.get('CODE_ALIAS_R00',0)
assert all(c['terms'][a][0]==c['terms'][b][0]=='NUM'and c['terms'][a][1]!=c['terms'][b][1]for a,b in r['disequalities'])
bad=copy.deepcopy(c);bad['templates'][-1]['disequalities'].pop(0)
try:e['ns']['replay'](bad)
except(AssertionError,KeyError,IndexError,ValueError,TypeError):pass
else:raise AssertionError('guard deletion accepted')
report={'status':'SAVED_OUTER_SOURCE_AND_NATIVE_PASS','sha256':hashlib.sha256(raw).hexdigest(),'export':r['name'],'reviewer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'rows':len(r['proof']),'guards':len(r['disequalities']),'bytes':len(raw),'terms':len(c['terms']),'negative_controls':['actual native guard deletion'],'seconds':time.monotonic()-START,'note':'Prior production stopped only on tuple/list in-memory versus serialized representation equality. Original saved certificate unchanged; full exact source and native proof replayed here.'}
assert report['seconds']<25
out=HERE/'outer-recovery-generation.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
