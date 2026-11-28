from context import *
from candidates import gate
from scan import *
from plans import lex
from intake import ops
import sys
if __name__=='__main__':
    mode,left,right,start,tries=sys.argv[1:]
    left,right,start,tries=map(int,(left,right,start,tries))
    word=assemble(gate(mode));cut=((left,141-right,left,len(word)-right),)
    import scan as sc
    sc.plans=lambda w:[(141-left-right,0,cut)]
    sc.scan(mode,2,tries,start)
