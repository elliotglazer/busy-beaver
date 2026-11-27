"""Price the EFA Horn emitter using pinned K215 register-language macros.
This measures only source emission, NOT a complete Turing machine.
"""
from pathlib import Path
import sys,json,hashlib
from collections import Counter
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'formula-encoding'))
import encoding_experiment as enc
import efa_algebra as alg
import efa_horn as horn
s,sp=enc.s,enc.sp

# Evaluate the exact program's axiom templates symbolically.
C=lambda a,b:('C',a,b)
P=lambda a,b:('P',a,b)
BR=lambda a,b:('BR',a,b)
values=dict(C=C,P=P,BR=BR,Z='0',S='1',L='5',R='9',ADD='13',MUL='17',EXP='21',MIN='25')
values['I']=P('5','9');values['B']=P('0',values['I']);values['T']=P(C('1','5'),'9')
values['D']=lambda f:P('5',P(f,'9'))
import types
symbol_globals=dict(alg.__dict__);symbol_globals.update(values)
symbol_globals['STEP']=types.FunctionType(alg.STEP.__code__,symbol_globals)
horn_globals=dict(horn.__dict__);horn_globals.update(values)
horn_globals['equation']=types.FunctionType(alg.axiom.__code__,symbol_globals)
horn_globals['E']=lambda a,b:('E',a,b)
horn_globals['Imp']=lambda a,b:('I',a,b)
symbol_axiom=types.FunctionType(horn.axiom.__code__,horn_globals)
axes=[symbol_axiom(i,'a','b','c') for i in range(22)]
inc=('CI',1)
four=((inc,inc),(inc,inc));two=(inc,inc);replaced=0

def shorten(t):
    global replaced
    if t==four:replaced+=1;return two
    if s.leaf(t):return t
    return tuple(shorten(x) for x in t)

pair2=shorten(enc.mac['I']);assert replaced==1
mac={k:enc.mac[k] for k in ('a','b','c')}
for n in (0,1,5,9,13,17,21,25):
    mac[str(n)]=enc.mac['Z'] if n==0 else sp.serial([enc.mac['Z']]+[inc]*n)
mac['C']=enc.mac['I'];mac['BR']=(enc.mac['I'],two)
mac['P']=(enc.mac['I'],(inc,two))
mac['I']=pair2;mac['E']=(pair2,inc)

def tokens(t):return [t] if isinstance(t,str) else tokens(t[1])+tokens(t[2])+[t[0]]
def balance(xs):
    if len(xs)==1:return xs[0]
    n=len(xs)//2
    return balance(xs[:n]),balance(xs[n:])
def subterms(t):
    yield t
    if not isinstance(t,str):
        yield from subterms(t[1:][0]);yield from subterms(t[1:][1])

if __name__=='__main__':
    flat=[t for ax in axes for t in tokens(ax)]
    source=balance([mac[t] for t in flat])
    sub=[t for ax in axes for t in subterms(ax)];unique=set(sub)
    result={'status':'EMITTER_ONLY_NOT_A_TM','templates':len(axes),'parameters':3,
      'target_formula':['E','0',['C','1','0']],'target_code':29,
      'function_codes':{'C':'4*Cantor','BR':'4*Cantor+2','P':'4*Cantor+3',
                        'Z':0,'S':1,'L':5,'R':9,'ADD':13,'MUL':17,'EXP':21,'MIN':25},
      'formula_codes':{'implication':'2*Cantor','equality':'2*Cantor+1'},
      'formula_nodes':len(sub),'unique_formula_nodes':len(unique),'macro_tokens':len(flat),
      'expanded_constructors':dict(Counter(t[0] for t in sub if not isinstance(t,str))),
      'unique_constructors':dict(Counter(t[0] for t in unique if not isinstance(t,str))),
      'combined_emitter_metrics':s.metrics(source),'combined_emitter_boundary':s.boundary(source),
      'unverified':['EFA reverse algebra translation','whole proof enumerator and selector',
                    'low-level macro semantics for all inputs','full allocation and physical TM',
                    'unbounded source-to-table simulation']}
    (HERE/'efa-horn-formulas.json').write_text(json.dumps(axes,indent=2)+'\n')
    (HERE/'efa-horn-emitter-source.json').write_text(json.dumps(s.sites(source),separators=(',',':'))+'\n')
    (HERE/'efa-horn-emitter-metrics.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))

