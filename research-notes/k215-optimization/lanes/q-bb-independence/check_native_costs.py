"""Independent, bounded check of M6 box step counts against literal native rows.
The unbounded proof is the cost annotation of M6.Native in runtime-lifting.txt.
This is not a formal B proof or a full quantified-Q machine verification.
"""
import hashlib,json
from pathlib import Path
from datetime import datetime,timezone
BASE=Path(__file__).resolve().parent
TABLE=BASE.parent/'q-machine/q-explicit-start/machine.native.tm'
UP=BASE.parent/'formula-encoding/pa196-backend/upstream/M6'

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def file(vs,mark=None):
    out=[]
    for i,v in enumerate(vs):out.extend([0,0 if i==mark else 1]+[1]*v)
    return out

def load():
    table={}
    for line in TABLE.read_text().splitlines():
        row=line.split()
        if len(row)==5 and not row[0].startswith('#'):
            q,b,w,d,q1=row
            assert d in ('L','R')
            key=int(q),int(b)
            assert key not in table
            table[key]=int(w),(1 if d=='R' else -1),int(q1)
    return table

def expected(kind,vs,r):
    v=vs.copy();prefix=sum(x+2 for x in vs[:r]);size=sum(x+2 for x in vs)
    if kind=='mark':
        return [51,36,25,48,32,33,22,55,60][r],file(vs),file(vs,r),1 if r==0 else 3,-1,2*prefix+3
    if kind=='inc':
        v[r]+=1;v.append(1)
        return 64,file(vs,r),file(v),40,-1,2*size+7
    assert kind=='dec'
    if v[r]:
        v[r]-=1
        return 0,file(vs,r),[1]+file(v),40,0,2*prefix+4
    return 0,file(vs,r),file(v),97,-1,2*prefix+7

def check(table,kind,vs,r):
    q,before,after,target,head_target,bound=expected(kind,vs,r)
    tape={i for i,b in enumerate(before) if b};wanted={i for i,b in enumerate(after) if b}
    h=0;rows=set()
    for time in range(bound+1):
        if time and (q,h,tape)==(target,head_target,wanted):
            assert time==bound,(kind,vs,r,time,bound)
            return rows,time
        if time==bound:break
        key=q,int(h in tape);rows.add(key)
        w,d,q=table[key]
        if w:tape.add(h)
        else:tape.discard(h)
        h+=d
    raise AssertionError((kind,vs,r,bound,q,h))

def main():
    table=load();files=[[0]*10,[1]*10,[0]*18,[30]*10]
    for seed in range(64):
        files.append([(seed*(i+3)+i*i+7*i)%17 for i in range(10+seed%8)])
    used=set();cases=0;steps=0
    for vs in files:
        for r in range(9):
            for kind in ('mark','inc','dec'):
                rows,t=check(table,kind,vs,r);used.update(rows);steps+=t;cases+=1
        F=sum(x+2 for x in vs)
        for r in range(9):
            raised=vs.copy();raised[r]+=1;raised.append(1)
            assert sum(x+2 for x in raised)==F+4
            if vs[r]:
                lowered=vs.copy();lowered[r]-=1
                assert sum(x+2 for x in lowered)==F-1
    # The exact affine identities from Native's scan decomposition.
    for P in range(11):
        for v in range(11):
            for R in range(11):
                F=P+(v+2)+R
                assert P+2+v+R+6+(F+1)==2*F+7
                assert P+3+P==2*P+3
                assert P+4+P==2*P+4
                assert P+7+P==2*P+7
    result={'checked_utc':datetime.now(timezone.utc).isoformat(),'pass':True,
      'kind':'bounded literal-native check plus exact affine identities; not formal proof',
      'native_table_sha256':sha(TABLE),'native_proof_sha256':sha(UP/'Native.lean'),
      'runtime_proof_sha256':sha(UP/'Runtime.lean'),
      'cases':cases,'literal_transitions_checked':steps,'distinct_native_rows':len(used),
      'exact_costs':{'mark':'2*F(prefix)+3','inc':'2*F(full)+7',
                     'dec_positive':'2*F(prefix)+4','dec_zero':'2*F(prefix)+7'},
      'file_growth':{'inc':4,'dec_positive':-1,'dec_zero':0},
      'all_box_cost_bound':'2*F(full)+7',
      'whole_quantified_machine_cost_proved':False}
    (BASE/'native-cost-review.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()
