from pathlib import Path
HERE=Path(__file__).resolve().parent
program=(HERE/'context_dp.py').read_text(encoding='utf-8-sig')
patch="""
source=source.replace('lo,hi=2885,4482','lo,hi=452,4560')
newtokens='''e.mac['TAIL']=sp.closed_forest(e.tree,4556,4560)[0]
oldbundle=e.parse(e.tokenize(2643,4556))[0]
vrel=oldbundle[1][1];delta=e.I(e.E('a','b'),e.Q('c',e.E('a','b')))
bundle=e.N(e.I(vrel,e.I(delta,e.nks('a','b','c'))))
tokens=tuple(x[0]for x in e.tokenize(452,479))+tuple(x[0]for x in e.tokenize(888,2643))+e.postfix(bundle)+('TAIL',);n=len(tokens)'''
source=source.replace(\"tokens=e.postfix(e.nks('a','b','c'));n=len(tokens)\",newtokens)
source=source.replace('context-dp-','enclosing-g-dp-')
source=source.replace('Unchanged K source; protected-state and three-bit context weighted heuristic. Exact physical allocation still required.','G removed and Delta added; original K seed retained. Exact calculus and physical allocation still required.')
"""
program=program.replace("exec(compile(source,'context_dp','exec'))",patch+"\nexec(compile(source,'enclosing_g_dp','exec'))")
exec(compile(program,'enclosing_g_generator','exec'))
