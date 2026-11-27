import itertools,json
from check_spines import build
from prune import prune,q

def main():
    tops=set()
    for word in itertools.product((0,1),repeat=7):
        rows=build(len(word),word)
        xs=q.proof_fields(rows)
        out=prune(xs,False)
        # The first MP after the sole GEN and its UI returns the instantiated spine.
        row=next(i for i,r in enumerate(rows) if r[0]==10)+2
        pos=1
        for _ in range(row): pos+=1+out[pos]
        f=out[pos+3:pos+3+out[pos+2]]
        ar=q.Arena(f)
        j=ar.parse(0,len(f),'f')
        got=[]
        for _ in word:
            a,b=ar.nodes[j].children
            part=ar.nodes[a]
            ts=f[part.start:part.end]
            got.append([q.Q_TOKENS[0],q.Q_TOKENS[2]].index(ts))
            j=b
        assert tuple(got)==tuple(reversed(word))
        tops.add(tuple(f))
    assert len(tops)==128
    print(json.dumps(dict(word_length=7,distinct_surviving_formulas=len(tops))))
if __name__=='__main__': main()
