"""Independent bounded review without executing the author's reporting code."""
import ast,json,math,types,hashlib
from pathlib import Path
HERE=Path(__file__).resolve().parent
OTHER=HERE.parents[1]/'logical-basis/bb195-metatheory'

def load_functions(path,namespace):
    tree=ast.parse(path.read_text(encoding='utf-8'))
    selected=ast.Module(body=[n for n in tree.body if isinstance(n,ast.FunctionDef)],type_ignores=[])
    exec(compile(selected,str(path),'exec'),namespace)
    return namespace

ref=load_functions(OTHER/'bounded-native-renaming.py',{'isqrt':math.isqrt})
impl=load_functions(OTHER/'bounded-native-renaming-trace.py',{'r':types.SimpleNamespace(**ref)})

def potential(cfg):
    total=0
    for n,phase,left,z,d,w in cfg[0]:
        if phase==0:total+=n.bit_length()
        elif phase==1:total+=ref['unpair'](n//4)[1].bit_length()
    return total

cases=accept=reject=transitions=packed=0
for c in range(257):
  for x in(1,2,3,5):
    for y in(1,2,3,5):
      m,configs=impl['execute'](c,x,y)
      final=configs[-1]
      try:expected=ref['numeric'](c,x,y)
      except AssertionError:
        assert final[3]==1;reject+=1
      else:
        assert final[3]==0 and final[1]==expected;accept+=1
      assert not final[0]
      for before,after in zip(configs,configs[1:]):
        assert impl['step'](before,x,y)==after
        assert potential(after)<=potential(before)<=m
        if before[0]and before[0][-1][1]==0 and before[0][-1][0]>0:
          assert potential(after)<potential(before)
        assert len(after[0])<=m and after[1].bit_length()<=2*m*m and after[2]<=m
        if c<20:
          word=impl['pack'](after,m)
          assert word.bit_length()<=32*m**3
          assert impl['unpack'](word,m)==after
          packed+=1
        transitions+=1
      cases+=1
report={'status':'INDEPENDENT_RENAMING_TRACE_REVIEW_PASS','inputs':cases,'accepted':accept,'rejected':reject,
        'transitions_checked':transitions,'configuration_pack_roundtrips':packed,
        'scope':'Finite independent transition/potential/packing diagnostics plus separate conventional proof review; no kernel theorem.'}
(HERE/'bounded-native-renaming-review.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(json.dumps(report))
