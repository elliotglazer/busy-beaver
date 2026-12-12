"""Measure finite verifier sensitivity. Surviving variants are not proof failures."""
from verify import *
from make import HERE
from collections import defaultdict


def run(path=None):
    n,raw,word = build(path)
    original = parse(raw,n)
    env = {}
    exec(compile(read_source(path,"arithmetic.py"),"arithmetic.py","exec"),env)
    prog = env["program"](word,0)
    initial,cold = boot(original)
    ext,_ = exterior(original)
    results = Counter()
    survivors = defaultdict(list)
    for (q,b),(w,d,p) in original.items():
        for tag,change in (("write",(1-w,d,p)),("move",(w,-d,p)),("next",(w,d,(p+1)%(n+1)))):
            t = original|{(q,b): change}
            try:
                if (q,b) in ext:
                    # Each selected mutation violates the exact row identity.
                    assert t[q,b]==original[q,b]
                if (q,b) in cold:
                    boot(t)
                closure(t,n,prog,initial)
            except (AssertionError, KeyError):
                results[tag] += 1
            else:
                survivors[tag].append([q,b])
    data = dict(sha256=sha256(raw).hexdigest(), variants=6*n,
                rejected=dict(results), surviving_arms=dict(survivors))
    print(json.dumps(data,indent=2))


if __name__=="__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--donor")
    run(parser.parse_args().donor)
