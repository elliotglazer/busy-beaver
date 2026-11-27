"""Helper-fold search restricted to the changed return/dispatch neighborhood."""
from pathlib import Path
R=Path(__file__).resolve().parent
code=(R/'helper_fold.py').read_text()
code=code.replace("R/'complete_contexts.py'","R/'push_return_contexts.py'")
code=code.replace('pairs=[]', "focus={17,125,129};neighborhood=focus|{t for(q,b),(w,d,t)in base.items()if q in focus}|{q for(q,b),(w,d,t)in base.items()if t in focus};pairs=[]")
code=code.replace('if p>=q:continue','if p>=q or not ({p,q}&neighborhood):continue')
code=code.replace("R/'helper206.tm'","R/'push-return-helper206.tm'")
code=code.replace("R/'helper-fold-receipt.json'","R/'push-return-targeted-helper-receipt.json'")
code=code.replace("'pairs_available':len(pairs)","'focus':sorted(focus),'neighborhood':sorted(neighborhood),'pairs_available':len(pairs)")
exec(compile(code,str(R/'helper_fold.py'),'exec'),{'__file__':str(R/'helper_fold.py')})
