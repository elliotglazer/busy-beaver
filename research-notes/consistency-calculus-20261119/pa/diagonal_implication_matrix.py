"""Finite logical matrices can refute, but cannot establish, completeness."""
from pathlib import Path
import itertools,json,time
P=Path(__file__).resolve().parent
def main():
    started=time.monotonic();count=0;model=None
    for flat in itertools.product(range(3),repeat=9):
        # Designated value 2, with modus ponens sound.
        if flat[6]==2 or flat[7]==2:continue
        I=lambda a,b:flat[3*a+b]
        count+=1
        if any(I(I(I(p,q),q),I(I(q,p),I(r,p)))!=2 for p,q,r in itertools.product(range(3),repeat=3)):continue
        bad=next(((p,q)for p,q in itertools.product(range(3),repeat=2)if I(p,I(q,p))!=2),None)
        if bad is not None:
            model={'implication_table':[flat[i:i+3]for i in range(0,9,3)],'designated':[2],'K_counterexample':bad};break
    result={'status':'FINITE_MATRIX_CHECK','tables_checked':count,'countermodel':model,'seconds':time.monotonic()-started,
      'scope':'Tests only the diagonal rho8 axiom with modus ponens, not the other quantified PA196 heads.'}
    (P/'diagonal-implication-matrix.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
if __name__=='__main__':main()
