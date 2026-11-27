"""Bounded donor-row folds involving only newly changed core states17/125/129."""
from pathlib import Path
R=Path(__file__).resolve().parent
code=(R/'complete_fold.py').read_text()
code=code.replace("R/'complete_contexts.py'","R/'push_return_contexts.py'")
code=code.replace('  for rowmask in (0,1,2,3):','  if not ({removed,retained}&{17,125,129}):continue\n  for rowmask in (0,1,2,3):')
code=code.replace("R/'complete206.tm'","R/'push-return-fold206.tm'")
code=code.replace("R/'complete-fold-receipt.json'","R/'push-return-targeted-fold-receipt.json'")
exec(compile(code,str(R/'complete_fold.py'),'exec'),{'__file__':str(R/'complete_fold.py')})
