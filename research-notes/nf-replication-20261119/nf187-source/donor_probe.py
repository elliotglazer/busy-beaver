from price import *
for (b,t),c in edges.items():
    if leaf(t) and t[0] in ["CC","CB"]:
        print(b,t,c.most_common())
