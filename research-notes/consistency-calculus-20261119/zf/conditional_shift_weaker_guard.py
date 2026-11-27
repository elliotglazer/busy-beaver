"""Price a conditional Shift with cache-only contradiction observation.

When H is zero, skip the old entire tail. Otherwise restore the tested
unit of H and run it. The later sum guard observes exactly T=0,H=1.
Root's proof compiler supplies a final cache-observation macro.
"""
from pathlib import Path
R=Path(__file__).resolve().parent
code=(R/'conditional_shift_compile.py').read_text()
start=code.index('variants=[]')
end=code.index('def calibrate(tail):')
variants="""variants=[]
variants.append(('weak-before-clear',(D(5),(I(5),oldtail))))
for order in [(I(1),I(6)),(I(6),I(1))]:
 variants.append(('weak-after-test-'+str(order[0][1]),(D(5),(clearT,seq(*order,copyH)))))
"""
code=code[:start]+variants+code[end:]
code=code.replace('5,t+h,0,0,8]','5,(t+h if h else 0),0,0,8]')
code=code.replace("'conditional-shift-'+ident", "'conditional-shift-'+ident")
code=code.replace("R/'conditional-shift-intake.json'", "R/'conditional-shift-weak-intake.json'")
code=code.replace('Tail leaves H=t+h and scratch6=0; unchanged CI6 and guard test sum=1.',
 'Tail leaves H=0 when old H=0, else H=t+h; scratch6=0. Unchanged guard observes exactly old T=0,H=1.')
exec(compile(code,str(R/'conditional_shift_compile.py'),'exec'))
