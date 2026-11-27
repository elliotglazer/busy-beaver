import alternate as a
for p,lo,hi in a.cuts:
    q=a.paths[lo]
    opts=[]
    for j in reversed(range(len(q))):
        if q[j]=="0":
            import bisect
            v=bisect.bisect_left(a.paths,q[:j]+"2");opts.append(v)
    print(lo,q,hi,[(x+1,y) for x,y in enumerate(opts) if y in (hi,3138)])
