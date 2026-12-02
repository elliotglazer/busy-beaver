from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
PREVIOUS=HERE.parent/'z-power-fold-20261127'
sys.path.insert(0,str(PREVIOUS))
from zschema import *
