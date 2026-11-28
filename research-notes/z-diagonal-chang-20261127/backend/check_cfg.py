"""Check both branches of every donor arithmetic instruction after erasing unconditional jumps."""
from bisect import bisect_left
from intake import S, nodes, old, match

def leaf_paths(i, path=""):
    children = nodes[i]
    if isinstance(children, str):
        yield path
    else:
        yield from leaf_paths(children[0], path+"0")
        yield from leaf_paths(children[1], path+"1")


def run():
    paths = list(leaf_paths(196))
    starts = {}
    for index, path in enumerate(paths):
        for stop in range(len(path) + 1):
            starts.setdefault(path[:stop],index)

    def locate(p):
        if p in starts:
            return starts[p]
        while p.endswith("0"):
            p=p[:-1]
            if p in starts: return starts[p]
        raise ValueError(p)

    def cut(path, digit, n):
        for _ in range(n):
            index = path.rfind(digit)
            assert index >= 0
            path = path[:index]
        return path

    def after(path):
        assert path
        value=int(path,2)+1
        assert value < 2**len(path)
        return locate(format(value,"0"+str(len(path))+"b"))

    graph=[]
    for (op,r),p in zip(old,paths,strict=True):
        if op=="inc": graph.append((op,r,after(p)))
        elif op=="dec": graph.append((op,r,after(cut(p,"0",1)),after(p)))
        elif op=="breakTo":graph.append(("jump",after(cut(p,"0",r))))
        elif op=="continueTo":graph.append(("jump",locate(cut(p,"1",r))))
        else:
            assert op=="halt"
            graph.append(("halt",))

    def first(g,i):
        seen=set()
        while g[i][0]=="jump":
            assert i not in seen
            seen.add(i)
            i=g[i][1]
        return i

    branches=0
    for i,j in match.items():
        a,b=graph[i],S["cfg"][j]
        assert a[:2]==tuple(b[:2])
        ra=[match[first(graph,k)] for k in a[2:]]
        rb=[first(S["cfg"],k) for k in b[2:]]
        assert ra==rb,(i,j,ra,rb)
        branches+=len(ra)
    assert match[first(graph,0)]==first(S["cfg"],0)
    return dict(arithmetic_sites=len(match),corresponding_successors=branches)

if __name__=="__main__":
    print(run())
