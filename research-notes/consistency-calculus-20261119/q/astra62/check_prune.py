import json
from pathlib import Path
from prune import prune, q

def main():
    terms=[q.Z,q.Succ(q.Z),q.Var(17),q.Succ(q.Var(35))]
    samples=[]
    for ax in q.EQ_AXIOMS:
        samples.append(q.proof_fields([(7,ax,[q.EQ_AXIOMS.index(ax)])]))
    for ax in q.Q_AXIOMS:
        samples.append(q.proof_fields([(8,ax,[q.Q_AXIOMS.index(ax)])]))
    for t in terms:
        for x in (0,17,35,2**100+1):
            for y in (0,1,2**131+1):
                a=q.Eq(q.Var(x),q.Var(x))
                f=q.Eq(t,t)
                ts=q.tokens(t)
                samples.append(q.proof_fields([(4,q.Imp(q.All(x,a),f),[len(ts),*ts])]))
                sh=q.All(x,a)
                samples.append(q.proof_fields([(4,q.Imp(q.All(x,sh),sh),[len(ts),*ts])]))
                d=q.Eq(q.Var(y),q.Z)
                samples.append(q.proof_fields([(0,q.Imp(a,q.Imp(d,a)),[])]))
    for t in terms:
        a=q.Eq(q.Var(0),q.Var(0))
        d=q.Eq(t,t)
        ts=q.tokens(t)
        samples.append(q.proof_fields([(7,q.EQ_AXIOMS[0],[0]),(4,q.Imp(q.All(0,a),d),[len(ts),*ts]),(9,d,[1,0]),(10,q.All(127,d),[2,127])]))
    samples.append(json.loads((Path(__file__).resolve().parents[1]/"ordinary-q-quantified-prefix.json").read_text())["fields"])
    a=q.Eq(q.Z,q.Z)
    b=q.Imp(a,a)
    c=q.All(1,a)
    samples += [q.proof_fields([row]) for row in [
        (1,q.Imp(q.Imp(a,q.Imp(b,c)),q.Imp(q.Imp(a,b),q.Imp(a,c))),[]),
        (2,q.Imp(q.Imp(q.Imp(a,b),a),a),[]),(3,q.Imp(q.F,c),[]),
        (5,q.Imp(q.All(0,q.Imp(a,b)),q.Imp(q.All(0,a),q.All(0,b))),[]),
        (6,q.Imp(a,q.All(100,a)),[])]]
    differences=[]
    for fields in samples:
        out=prune(fields,False)
        before=q.encode_fields(fields).bit_length()
        after=q.encode_fields(out).bit_length()
        differences.append(before-after)
    print(json.dumps(dict(prefixes=len(samples),strict_bit_reductions=sum(d>0 for d in differences),max_bits_saved=max(differences),max_bits_added=-min(0,min(differences)))))
if __name__=="__main__":
    main()
