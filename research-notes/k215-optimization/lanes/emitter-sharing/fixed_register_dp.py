from pathlib import Path
HERE=Path(__file__).resolve().parent
source=(HERE/'nks_dp.py').read_text(encoding='utf-8-sig')
source=source.replace('lo,hi=2885,4482','lo,hi=2643,4556')
newtokens="""e.mac['GATE']=s.tree(json.loads((HERE/'early-gate-source.json').read_bytes()))
e.mac['C3']=(('CD',3),('CC',1));e.mac['C5']=(('CD',5),('CC',1))
vrel=e.parse(e.tokenize(2643,2885))[0]
tokens=e.postfix(vrel)+('GATE',)+e.postfix(e.nks_variant('a','b','c',True,True))+('I','F','I');n=len(tokens)"""
source=source.replace("tokens=e.postfix(e.nks_minus('a','b','c'));n=len(tokens)",newtokens)
source=source.replace('{(lo,hi):replacement}',"{(lo,hi):replacement,(4556,4578):e.mac['C3'],(4578,4590):e.mac['C5']}").replace('{(lo,hi):expand(q)}',"{(lo,hi):expand(q),(4556,4578):e.mac['C3'],(4578,4590):e.mac['C5']}")
source=source.replace('nks-dp-','fixed-register-dp-')
source=source.replace('New negative-matrix K schema; macro arithmetic contracts inherited but new schema proof and physical allocation still required.','Fixed-role negative-safe K with early original guard; a=0,b=1,c:=2*c. Gate tested on500 inputs only; full correctness and physical allocation open.')
exec(compile(source,'fixed_register_dp','exec'))

