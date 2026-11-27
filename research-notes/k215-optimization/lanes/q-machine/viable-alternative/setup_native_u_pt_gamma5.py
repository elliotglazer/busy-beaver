"""Exact whole-capture outputPT Gamma5 intake and paid intermediate syntax."""
from pathlib import Path
from functools import lru_cache
import hashlib
OUT=Path(__file__).resolve().parent;W=OUT.parents[2]
p=OUT/'build_native_u_output_pt_gamma5_forward_v2.py';assert hashlib.sha256(p.read_bytes()).hexdigest()=='4c8d143932f53268699c4fb086a1f96c7bcb97ea86a82a112e08b55e49461390'
g={'__file__':str(p)};exec(compile(p.read_text(encoding='utf-8-sig').split('try:\n proof=align_one(A,B)')[0],str(p),'exec'),g)
old,new=g['A'],g['B'];O,S,U,intake=g['old'],g['source'],g['U'],g['intake'];UPIN,INTAKEPIN=g['UPIN'],g['INTAKEPIN'];pa,pb=g['pa'],g['pb']
ren={101:30,29:31,22:32,23:33};moves={}
@lru_cache(None)
def move(a):
 if a[0]in('F','R'):return a
 if a[0]=='I':return('I',move(a[1]),move(a[2]))
 x,b=a[1:];y=ren.get(x,x)
 if y!=x:assert y not in g['fv'](b)-{x};moves[x]=moves.get(x,0)+1;b=g['subst'](b,x,y)
 return('Q',y,move(b))
middle=move(old);assert moves=={x:1 for x in ren};pm=g['fields'](middle,(30,31,32,33,6,7));oldfilter=pm['Filter'];filtermoves={}
@lru_cache(None)
def movefilter(a):
 if a[0]in('F','R'):return a
 if a[0]=='I':return('I',movefilter(a[1]),movefilter(a[2]))
 x,b=a[1:];y={6:34,7:35}.get(x,x)
 if y!=x:assert y not in g['fv'](b)-{x};filtermoves[x]=filtermoves.get(x,0)+1;b=g['subst'](b,x,y)
 return('Q',y,movefilter(b))
partial=movefilter(oldfilter);assert filtermoves=={6:1,7:1}
@lru_cache(None)
def replace(a):
 if a==oldfilter:return partial
 if a[0]in('F','R'):return a
 if a[0]=='I':return('I',replace(a[1]),replace(a[2]))
 return('Q',a[1],replace(a[2]))
member_middle=replace(middle);pmm=g['fields'](member_middle,(30,31,32,33,34,35))
assert pmm['WellT']==pm['WellT']and 6 in g['labs'](pmm['WellT'])and 7 in g['labs'](pmm['WellT'])
assert pmm['NbA']==g['nb'](100,34,30)and pmm['NbB']==g['nb'](100,35,31)
assert g['fv'](member_middle)=={1,28}
