"""Conditional Shift with observation of the incoming cache alone.

The selected positive cache is copied after discarding old top. Thus the
unchanged root test sees H, not old T+H. When H=0 the tail is skipped.
"""
from pathlib import Path
R=Path(__file__).resolve().parent
code=(R/'conditional_shift_compile.py').read_text()
start=code.index('variants=[]');end=code.index('def calibrate(tail):')
variants="""variants=[]
clear_discard=(D(1),C(1))
new_positive_tail=(clear_discard,copyH)
variants.append(('cache-before-clear',(D(5),(I(5),new_positive_tail))))
for order in [(I(1),I(6)),(I(6),I(1))]:
 variants.append(('cache-after-test-'+str(order[0][1]),(D(5),(clear_discard,seq(*order,copyH)))))
"""
code=code[:start]+variants+code[end:]
code=code.replace('5,t+h,0,0,8]','5,h,0,0,8]')
code=code.replace('{17,11,74,125,128,129}', '{17,11,74,100,125,128,129}')
code=code.replace("('CC',2):(0,-1,15)","('CC',1):(0,-1,2),('CC',2):(0,-1,15)")
code=code.replace("R/'conditional-shift-intake.json'", "R/'conditional-shift-cache-intake.json'")
code=code.replace('Tail leaves H=t+h and scratch6=0; unchanged CI6 and guard test sum=1.',
 'Tail preserves original H and leaves scratch6=0. Unchanged guard observes exactly original H=1.')
exec(compile(code,str(R/'conditional_shift_compile.py'),'exec'))
