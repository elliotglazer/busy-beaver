from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'formula-encoding/pa196-backend'))
from baseline import *
groups,paths=b.decoder_map(T,tree)
BASE=HERE
