"""Bounded contextual fold search for the semantic no-zero-push variant."""
from pathlib import Path
import sys
R=Path(__file__).resolve().parent
helper='--helper'in sys.argv
source=R/('helper_fold.py'if helper else'complete_fold.py')
code=source.read_text().replace("R/'complete_contexts.py'","R/'no_push_contexts.py'")
code=code.replace("R/'helper206.tm'","R/'no-push-helper206.tm'").replace("R/'complete206.tm'","R/'no-push-fold206.tm'")
code=code.replace("R/'helper-fold-receipt.json'","R/'no-push-helper-fold-receipt.json'").replace("R/'complete-fold-receipt.json'","R/'no-push-fold-receipt.json'")
exec(compile(code,str(source),'exec'),{'__file__':str(source)})
