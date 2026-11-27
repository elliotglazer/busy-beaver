from pathlib import Path
import hashlib,time,json
HERE=Path(__file__).resolve().parent;W=HERE.parents[2];E=W/'lanes/equality-seed/full-q-n-calculus'
START=time.monotonic()
seed=E/'build_native_canonical_u_input_p_gamma5_outer.py'
assert hashlib.sha256(seed.read_bytes()).hexdigest()=='b0d0d563f1859a16d02c91278b51c6a9fdec601ad69f34e8fb83bddfc5c84fca'
g={'__file__':str(seed)};exec(compile(seed.read_text().split('\nstart=time.monotonic();out=None;error=None')[0],str(seed),'exec'),g)
A=g['conjuncts'](g['COMMON'])[2];B=g['conjuncts'](g['midparts'][-1])[2]
assert A==g['subst'](g['parse'](g['x'],7436),31,26)and B==g['parse'](g['d'],1092)
def shape(f):
 if f[0]=='Q':return ('Q',f[1],shape(f[2]))
 if f[0]=='I':
  try:
   aa,bb=g['anda'](f);return ('AND',shape(aa),shape(bb))
  except AssertionError:pass
  if f[2]==('F',):
   a=f[1]
   if a[0]=='Q'and a[2][0]=='I'and a[2][2]==('F',):return ('EX',a[1],shape(a[2][1]))
  return ('I',cut(f[1]),shape(f[2]))
 return cut(f)
def cut(f):
 if f[0]in('R','E','F'):return f
 if f[0]=='Q':return ['Q',f[1],'...']
 return [f[0],'...']
print(json.dumps({'source':shape(A),'target':shape(B),'seconds':time.monotonic()-START}))
