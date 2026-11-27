"""Reuse reviewed bounded fold search against fresh nip207 contexts."""
from pathlib import Path
import sys
R=Path(__file__).resolve().parent
helper='--helper'in sys.argv
source=R/('helper_fold.py'if helper else'complete_fold.py')
code=source.read_text().replace("R/'complete_contexts.py'","R/'nip_contexts.py'")
code=code.replace("R/'helper206.tm'","R/'nip-helper206.tm'").replace("R/'complete206.tm'","R/'nip-fold206.tm'")
code=code.replace("R/'helper-fold-receipt.json'","R/'nip-helper-fold-receipt.json'").replace("R/'complete-fold-receipt.json'","R/'nip-fold-receipt.json'")
exec(compile(code,str(source),'exec'),{'__file__':str(source)})
