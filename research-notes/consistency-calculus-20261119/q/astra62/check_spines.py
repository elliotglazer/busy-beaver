"""Fixed-conclusion shared proof family with forced wide implicative spines."""
import json
from prune import prune,q
from vacuity import transform
def build(d,word=None):
    rows=[]
    def put(rule,f,ann=()):
        rows.append((rule,f,list(ann)))
        return len(rows)-1
    def mp(i,j):
        f=rows[i][1]
        assert f[1]==rows[j][1]
        return put(9,f[2],(i,j))
    def ui(x,a,t,b):
        ts=q.tokens(t)
        return put(4,q.Imp(q.All(x,a),b),(len(ts),*ts))
    x=17
    base=q.EQ_AXIOMS[0]
    orig=put(7,base,(0,))
    if word is None: word=(0,)*d
    assert len(word)==d
    atoms=[q.Q_AXIOMS[0],q.Q_AXIOMS[2]]
    args={bit:put(8,atoms[bit],((0,2)[bit],)) for bit in sorted(set(word))}

    a=q.Eq(q.Var(x),q.Var(x))
    i=mp(ui(0,base[2],q.Var(x),a),orig)
    bz=q.Eq(q.Z,q.Z)
    for bit in word:
        b=atoms[bit]
        f=rows[i][1]
        k=put(0,q.Imp(f,q.Imp(b,f)))
        i=mp(k,i)
        bz=q.Imp(b,bz)
    f=rows[i][1]
    gen=put(10,q.All(x,f),(i,x))
    i=mp(ui(x,f,q.Z,bz),gen)
    for bit in reversed(word): i=mp(i,args[bit])
    assert rows[-1][1]==q.Eq(q.Z,q.Z)
    assert len(set(r[1] for r in rows))==len(rows)
    return rows

def main():
    data=[]
    for d in (4,8,16,32,64):
        rows=build(d)
        xs=q.proof_fields(rows)
        q.check_fields(xs,require_refutation=False)
        assert transform(rows)==rows
        out=prune(xs,False)
        # Independently parse the entire output and find the longest implication spine.
        pos,max_spine=1,0
        while pos<len(out):
            length=out[pos+2]
            ar=q.Arena(out)
            j=ar.parse(pos+3,pos+3+length,'f')
            spine=0
            while ar.nodes[j].tag=='i':
                spine+=1
                j=ar.nodes[j].children[1]
            max_spine=max(max_spine,spine)
            pos+=1+out[pos]
        assert out[0]==len(rows) and max_spine>=d
        data.append(dict(d=d,rows=len(rows),input_bits=q.encode_fields(xs).bit_length(),
                         pruned_bits=q.encode_fields(out).bit_length(),surviving_spine=max_spine))
    print(json.dumps(data))
if __name__=='__main__': main()

