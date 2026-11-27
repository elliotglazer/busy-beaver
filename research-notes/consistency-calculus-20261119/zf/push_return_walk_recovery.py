"""One bounded recovery run; preserve the unreadable original receipt."""
from pathlib import Path
R=Path(__file__).resolve().parent
code=(R/'push_return_rotation_walk.py').read_text()
code=code.replace('push-return-coordinated-rotation-walk.json','push-return-coordinated-rotation-walk-recovery.json')
exec(compile(code,str(R/'push_return_rotation_walk.py'),'exec'),{'__file__':str(R/'push_return_rotation_walk.py')})
