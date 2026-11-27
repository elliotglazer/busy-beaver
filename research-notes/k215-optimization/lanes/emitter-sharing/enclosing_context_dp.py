from pathlib import Path
HERE=Path(__file__).resolve().parent
# Reuse context-DP generator, altering only its final source before execution.
program=(HERE/'context_dp.py').read_text(encoding='utf-8-sig')
patch="""
source=source.replace('lo,hi=2885,4482','lo,hi=641,4560')
source=source.replace(\"tokens=e.postfix(e.nks('a','b','c'));n=len(tokens)\",\"e.mac['TAIL']=sp.closed_forest(e.tree,4556,4560)[0];tokens=tuple(x[0] for x in e.tokenize(641,4556))+('TAIL',);n=len(tokens)\")
source=source.replace('context-dp-','enclosing-context-dp-')
"""
program=program.replace("exec(compile(source,'context_dp','exec'))",patch+"\nexec(compile(source,'enclosing_context_dp','exec'))")
exec(compile(program,'enclosing_context_generator','exec'))
