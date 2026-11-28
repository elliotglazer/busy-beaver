"""Relabel Chang's Foundation variable families to match the physical formula palette."""
def foundation_pair(a, b):
    return b*b+a if a < b else a*a+a+b


def permute(n):
    cycles=((2,3),(4,5,6,9),(15,17),(21,26),(28,37))
    for cycle in cycles:
        if n in cycle:
            return cycle[(cycle.index(n)+1) % len(cycle)]
    return n


def run():
    assert sorted(map(permute,range(39)))==list(range(39))
    assert permute(0)==0
    ys=[permute(1+foundation_pair(0,j)) for j in range(7)]
    reserved=[permute(1+foundation_pair(1,j)) for j in range(3)]
    assert ys==[1,3,6,10,15,21,28] and reserved==[2,5,9]
    # The general disjointness follows from pairing injectivity and a permutation.
    for f in range(3):
        for j in range(38):
            assert permute(1+foundation_pair(2+f,j)) not in set(ys+reserved+[0])
    return dict(fixed_above=37, set_shell_labels=ys, reserved_labels=reserved)

if __name__=="__main__":
    print(run())
