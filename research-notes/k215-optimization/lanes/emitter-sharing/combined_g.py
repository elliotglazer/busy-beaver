from pathlib import Path
import sys,itertools,time,json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'formula-encoding'))
import encoding_experiment as e
I,Q,E,N=e.I,e.Q,e.E,e.N
oldbundle=e.parse(e.tokenize(2643,4556))[0]
vrel=oldbundle[1][1]
delta=I(E('a','b'),Q('c',E('a','b')))
source=(HERE/'nks_dp.py').read_text(encoding='utf-8-sig')
source=source.replace('lo,hi=2885,4482','lo,hi=2643,4556')
source=source.replace('if j<=lo or i>=hi:fixed|=masks[q];return',"ranges=[(479,888),(lo,hi)]\n if all(j<=a or i>=b for a,b in ranges):fixed|=masks[q];return\n if any(a<=i and j<=b for a,b in ranges):return")
source=source.replace("tokens=e.postfix(e.nks_minus('a','b','c'));n=len(tokens)","tokens=e.postfix(VARIANT_AST);n=len(tokens)")
source=source.replace('{(lo,hi):replacement}','{(479,888):None,(lo,hi):replacement}').replace('{(lo,hi):expand(q)}','{(479,888):None,(lo,hi):expand(q)}')
source=source.replace('for row in results[:3]:','for row in results[:1]:')
source=source.replace('print(json.dumps(report,indent=2))',"print(json.dumps({'tag':VARIANT_TAG,'best':results[0] if results else None,'seconds':report['seconds']}),flush=True)")
source=source.replace('New negative-matrix K schema; macro arithmetic contracts inherited but new schema proof and physical allocation still required.','G removed, guarded Delta inserted; macro arithmetic inherited but changed axiom-stack routing, calculus calibration and physical allocation remain open.')
summary=[];start=time.monotonic()
for safe,swap in itertools.product([0,1],repeat=2):
 tag=f'combined-g-{safe}{swap}'
 nks=e.nks_variant('a','b','c',True,True) if safe else e.nks('a','b','c')
 a,b=(vrel,delta) if swap else (delta,vrel)
 formula=N(I(a,I(b,nks)))
 text=source.replace('nks-dp-',tag+'-')
 env={'__file__':str(HERE/'nks_dp.py'),'__name__':'__main__','VARIANT_AST':formula,'VARIANT_TAG':tag}
 exec(compile(text,tag,'exec'),env)
 summary.append({'tag':tag,'safe_negative':safe,'delta_second':swap,'best':env['results'][0] if env['results'] else None});del env
(HERE/'combined-g-summary.json').write_text(json.dumps({'seconds':time.monotonic()-start,'variants':summary},indent=2)+'\n')
