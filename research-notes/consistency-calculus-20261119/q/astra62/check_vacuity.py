import json
from vacuity import q, transform, erase

def check(rows):
    q.check_fields(q.proof_fields(rows),require_refutation=False)
    out=transform(rows)
    q.check_fields(q.proof_fields(out),require_refutation=False)
    assert out[-1][1]==erase(rows[-1][1])
    return len(out)
def main():
    cases=[]
    x=2**99+3
    a=q.Eq(q.Var(x),q.Z)
    b=q.Eq(q.Z,q.Z)
    for u in (a,b):
        for v in (a,b):
            f=q.Imp(q.All(x,q.Imp(u,v)),q.Imp(q.All(x,u),q.All(x,v)))
            cases.append([(5,f,[])])
    cases.extend([[(7,f,[i])] for i,f in enumerate(q.EQ_AXIOMS)])
    cases.extend([[(8,f,[i])] for i,f in enumerate(q.Q_AXIOMS)])
    for y in (17,x):
        left=q.All(17,q.Eq(q.Var(x),q.Var(x)))
        right=q.All(17,q.Eq(q.Z,q.Z))
        f=q.Imp(q.All(x,left),right)
        cases.append([(4,f,[1,1])])
        f=q.Imp(q.All(y,q.All(y,a)),q.All(y,a))
        cases.append([(4,f,[1,1])])
    gen=[(7,q.EQ_AXIOMS[0],[0])]
    for j in range(50): gen.append((10,q.All(x,gen[-1][1]),[j,x]))
    cases.append(gen)
    counts=[check(rows) for rows in cases]
    print(json.dumps(dict(cases=len(cases),output_rows=sum(counts),mixed_QK_rows=counts[1:3],gen_input_rows=len(gen),gen_output_rows=counts[-1])))
if __name__=="__main__": main()
