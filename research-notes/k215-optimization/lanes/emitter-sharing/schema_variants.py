from pathlib import Path
import sys,itertools,time,json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'formula-encoding'))
import encoding_experiment as e
I,R,Q,N=e.I,e.R,e.Q,e.N

def req(b,k,m,pulled):
 x=Q(b,I(R(b,k),m))
 return Q(b,I(x,m)) if pulled else I(x,Q(b,m))
def candidate(rootpull,innerpull,contra,swap):
 a,b,c='a','b','c';m=c
 sub=Q(c,I(R(c,a),R(c,b)))
 closreq=Q(a,I(sub,req(b,c,m,innerpull)))
 witness=Q(a,I(closreq,m))
 mem=R(b,c)
 clos=Q(b,I(witness,N(mem)) if contra else I(mem,N(witness)))
 rootreq=req(b,c,m,rootpull)
 return Q(c,I(rootreq,N(clos)) if swap else I(clos,N(rootreq)))
source=(HERE/'nks_dp.py').read_text(encoding='utf-8-sig')
source=source.replace("tokens=e.postfix(e.nks_minus('a','b','c'));n=len(tokens)","tokens=e.postfix(VARIANT_AST);n=len(tokens)").replace('for row in results[:3]:','for row in results[:1]:')
source=source.replace('print(json.dumps(report,indent=2))',"print(json.dumps({'tag':VARIANT_TAG,'best':results[0] if results else None,'seconds':report['seconds']}),flush=True)")
summary=[];start=time.monotonic()
for vals in itertools.product([0,1],repeat=4):
 tag='variant-'+''.join(map(str,vals));text=source.replace('nks-dp-',tag+'-')
 env={'__file__':str(HERE/'nks_dp.py'),'__name__':'__main__','VARIANT_AST':candidate(*vals),'VARIANT_TAG':tag}
 exec(compile(text,tag,'exec'),env)
 summary.append({'tag':tag,'forms':vals,'best':env['results'][0] if env['results'] else None})
 del env
 if time.monotonic()-start>70:break
(HERE/'schema-variants-summary.json').write_text(json.dumps({'seconds':time.monotonic()-start,'variants':summary},indent=2)+'\n')
