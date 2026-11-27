"""Bounded helper merges restricted to the one newly added loop state."""
from pathlib import Path
R=Path(__file__).resolve().parent
code=(R/'helper_fold.py').read_text()
code=code.replace("R/'complete_contexts.py'","R/'transfer_contexts.py'")
code=code.replace('if p>=q:continue','if p>=q or q!=210:continue')
code=code.replace("R/'helper206.tm'","R/'transfer-helper207.tm'")
code=code.replace("R/'helper-fold-receipt.json'","R/'transfer-helper207-search-receipt.json'")
exec(compile(code,str(R/'helper_fold.py'),'exec'),{'__file__':str(R/'helper_fold.py')})
