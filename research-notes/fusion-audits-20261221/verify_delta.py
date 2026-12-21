"""Read-only cross-check of LT162. No upstream code is imported or executed.

    python -B verify_delta.py /path/to/lt-bb162 LT164-evidence.zip [LT162.tex]

The zip is optional. With it, check the delta against the old program.
With the final argument, compare both literal appendices against the source.
Uses Python 3.10 or later, standard library only, and no network.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys
import zipfile

if not __debug__:
    raise RuntimeError("Please enable Python assertions.")
src = Path(sys.argv[1])

def read(file):
    # Compare the LF Git objects even in a CRLF checkout.
    return (src / file).read_bytes().replace(b"\r\n", b"\n")

def digest(data):
    return sha256(data).hexdigest()

manifest = read("SHA256SUMS")
assert sha256(b"").digest_size == 32
required = {
    "LT162.tm": "3f128c8e2b8becc02f2a025ef45cc88cacb720fdbf6460d32369dd885b1585c6",
    "word.txt": "63c5aa05cf2756178d171b060c616bce4124ffbfe2499234d416254be80795ce",
    "sites.tsv": "a1f7dec103196b9ea6e5c5ce0443a274e1104c7a0a17a60a7f9633e59151a4a8",
}
hashes = {}
for line in manifest.decode("ascii").splitlines():
    expected, name = line.split("  ")
    assert name not in hashes and (src / name).resolve().is_relative_to(src.resolve())
    assert digest(read(name)) == expected, name
    hashes[name] = expected
assert len(hashes) == 24 and required.items() <= hashes.items()
print("Verified 24 manifest entries and three pinned LF hashes.")

word = read("word.txt").decode("ascii").splitlines()
assert len(word) == 11 and sum(map(len,word)) == 217 and "C" in word[-1]
print("Letters", Counter("".join(word)))
if len(sys.argv) > 2:
    z = Path(sys.argv[2])
    assert digest(z.read_bytes()) == "9a7140f4893cac58d842146e26c8ef59daf54d516b7e2e52b5b6a02567aee825"
    with zipfile.ZipFile(z) as bundle:
        old, = [n for n in bundle.namelist() if n.endswith("micro/challenge/qc0-164/word.txt")]
        prev = bundle.read(old).decode("ascii").splitlines()
    assert len(prev) == 11 and sum(map(len,prev)) == 219
    assert prev[0].count("CCZ*+*") == 2
    assert [prev[0].replace("CCZ*+*", "ZCZ**"), *prev[1:]] == word
    print("Only row one changed. Two substitutions account for the entire word delta.")

# Construct the actual unabridged postfix strings from the mathematics.
def pair(x,y): return x+y+"*"
def odd(x,y): return x+y+"*+"
def act(f,x): return pair(x,f)
def it(x): return pair(x,"Z")
def succ(x): return act("Z+",x)
def F(x,y): return act("Z",odd(y,x))
def D(x,y,z): return act("Z",succ(odd(y,odd(x,z))))
a,b,c,z = "ABCZ"
h = act(it(c),z)
t = odd(b,a)
def L(x): return act(c,x)
def N(x): return act(it(c),odd(b,x))
assert word == [
    pair(L(h),D(L(z),L(succ(h)),L(b))),
    odd(pair(c,b),pair(act(a,c),act(a,b))),
    pair(F(succ(b),a),F(F(succ(b),succ(a)),b)),
    pair(b,D(a,a,b)),
    odd(pair(c,b),odd(pair(c,a),pair(b,a))),
    pair(act(it(a),odd(b,z)),b),
    odd(pair(c,a),pair(t,act(odd(z,c),b))),
    pair(act(pair(a,c),b),L(act(a,b))),
    pair(F(succ(b),F(c,succ(t))),D(z,F(t,succ(b)),c)),
    pair(N(succ(a)),L(N(a))),
    pair(odd(act(a,b),L(b)),act(odd(a,c),b)),
]

def Q(x,y): return (x+y)*(x+y+1)//2+y
def value(row,rank):
    stack = []
    fields = {"A":rank,"B":0,"C":41-rank,"Z":0}
    for symbol in row:
        if symbol == "*":
            y,x = stack.pop(),stack.pop()
            stack.append(2*Q(y,x))
        elif symbol == "+":
            stack[-1] += 1
        else:
            stack.append(fields[symbol])
    out, = stack
    return out

outputs = [value(row,r) for r in reversed(range(10)) for row in word]
assert len(outputs) == 110 and min(outputs) == min(outputs[:-2]) == 28
assert max(x.bit_length() for x in outputs) == 1385
assert outputs[-1] >= 41 and 2*Q(31,0)+1 == 993
assert Q(6,Q(2,0)) == 48 and Q(1,Q(0,0)) == 1
obs = [x+1 for x in outputs[-3::-1]] + [994,6]
assert len(obs) == 110 and 2 not in obs
print("All formulas, launch expressions and 110 observations agree.")

# Check the transition system, including exact support after the prefix.
rows = read("LT162.tm").decode("ascii").splitlines()
assert len(rows) == 324
tm = {}
for i,line in enumerate(rows):
    r,b,bit,move,q = line.split()
    assert (int(r),int(b)) == divmod(i,2)
    assert bit in ("0","1") and move in ("L","R") and 0 <= int(q) <= 162
    tm[divmod(i,2)] = (int(bit),1 if move == "R" else -1,int(q))
assert [(k,v) for k,v in tm.items() if v[2] == 162] == [((44,0),(0,-1,162))]
reachable = {0}
for _ in range(162):
    reachable |= {q for (p,b),(_,_,q) in tm.items() if p in reachable}
assert reachable == set(range(163))

def window(addr):
    assert 0 <= addr < 2**39
    return [int(x) for x in f"{(2**40-1)^addr:040b}" + "1000101011"]

ones = set()
q,j = 0,49
for step in range(432506):
    bit,dr,q = tm[q,int(j in ones)]
    (ones.add if bit else ones.discard)(j)
    j += dr
prefix = "1"*444 + "00" + "".join("1"*(v+1)+"0" for v in [0,0,9,0,31,0,49])
target = {-1-i for i,bit in enumerate(prefix) if bit == "1"}
target |= {i for i,bit in enumerate(window(342) + [0,0,1]) if bit}
assert (q,j) == (127,39) and ones == target and len(ones) == 581
print("Blank launch verified at 432506 moves with 581 ones, exact tape and head.")

for p in range(7,25):
    assert tm[p,0] == (0,-1,{7:47,16:3}.get(p,p-1))
for p in [47,*range(7,25),6,25,26]:
    assert tm[p,1] == (1,1 if p in (6,25,26) else -1,p)
tiles = """
47 0 0 2 -1 1 1
2 0 11 47 -1 01 1
6 0 00 26 2 00 2
6 0 01 6 1 01 3
3 1 01 6 2 01 3
3 1 11 5 2 10 7
2 1 001 5 3 010 2
5 1 01 5 2 10 5
5 1 001 5 3 010 4
5 1 0001 25 3 0011 4
3 0 0011 25 1 0101 3
25 0 01 25 2 01 2
25 0 001 25 3 001 9
3 0 001 25 2 010 4
"""
for tile in tiles.strip().splitlines():
    p,h,inp,dst,end,out,ticks = tile.split()
    p,h,tape = int(p),int(h),list(map(int,inp))
    for _ in range(int(ticks)):
        assert 0 <= h < len(tape)
        tape[h],dr,p = tm[p,tape[h]]
        h += dr
    assert (p,h,tape) == (int(dst),int(end),list(map(int,out)))
print("Selector scans, 13 tiles and alternative installation endpoint verified.")

# Read the submitted graph as a certificate. Walk its edges to recognize
# each fragment in forward order. Do not regenerate a proposed site layout.
registers = "OTRBCLSW"
graph,mask,addr = {},{},{}
for i,row in enumerate(read("sites.tsv").decode("ascii").splitlines()[1:]):
    si,sop,ok,fail,pos,ad = row.split("\t")
    assert str(i) == si and sop[0] in registers
    assert sop[1] == ("+" if fail == "-" else "-")
    graph[i] = (sop,(int(ok),) if fail == "-" else (int(ok),int(fail)))
    mask[i] = set(pos)
    addr[i] = int(ad)
assert len(graph) == 2904 and len(set(addr.values())) == 2621
assert Counter(len(ed) for op,ed in graph.values()) == {1:1543,2:1361}
seen = set()

def instr(i,op):
    assert i not in seen and graph[i][0] == op, (i,op)
    seen.add(i)
    return graph[i][1]

def test(i,r): return instr(i,r+"-")
def inc(i,r): return instr(i,r+"+")[0]

def drain(i,donor,targets):
    j,out = test(i,donor)
    for r in targets:
        j = inc(j,r)
    assert j == i
    return out

def split(i,r):
    go,empty = test(i,r)
    have,roll = test(go,"L")
    assert inc(have,"O") == inc(drain(roll,"O","L"),"L") == i
    return drain(empty,"O",r)

def pack(i,targets):
    head = inc(i,"T")
    go,empty = test(head,"L")
    assert inc(go,"O") == i
    again,last = test(drain(empty,"T","L"),"L")
    assert again == head
    return drain(last,"O",targets)

def letters(i,string):
    for ch in string:
        if ch == "+":
            i = inc(i,"T")
        elif ch == "*":
            i = pack(split(i,"S"),"TT")
        else:
            i = pack(drain(i,"S","L"),"S")
            if ch != "Z":
                r = "R" if ch == "A" else ch
                i = drain(drain(i,r,"LT"),"L",r)
    return i

assert letters(2865,"Z") == 2855 and letters(2855,"C*+") == 2822
assert letters(inc(2822,"C"),"".join(word)) == 55
assert test(55,"R") == (2822,54) and letters(54,"B*") == 22
assert test(22,"C") == (21,20) and test(21,"T") == (22,16)
assert test(drain(20,"B","TT"),"T") == (22,16)
assert test(drain(16,"B","T"),"C") == (2866,13)
assert test(13,"C") == (12,10) and test(12,"C") == (11,10)
assert test(11,"C") == (10,-1)
pop = split(drain(10,"C",""),"S")
assert drain(pop,"L","C") == 2903
some,empty = test(2903,"S")
assert drain(inc(some,"O"),"O","S") == 2887
assert drain(empty,"T","") == 2898
more,done = test(inc(2898,"T"),"C")
assert inc(more,"W") == 2898 and pack(done,"S") == 2887
assert drain(split(2887,"W"),"L","R") == 2877
assert drain(split(2877,"W"),"L","B") == 2867
assert test(2867,"R") == (2866,13) and test(2866,"R") == (2865,54)
assert seen == set(graph)
print("All 2904 sites recognized once, with all branch targets verified.")

# Check every edge separately against the declared windows, using the
# source mask after the edge operation. Include both results at every test.
counts = Counter()
def route(q,h,tape,dest,may):
    if dest >= 0:
        assert may <= mask[dest]
    counts["phases"] += 1
    for moves in range(1,334):
        assert 0 <= h < len(tape)
        tape[h],dr,q = tm[q,tape[h]]
        h += dr
        if q == 162:
            assert dest == -1
            counts["halt"] += 1
            break
        if h != -1:
            continue
        assert tape[0] == 1 and (8 <= q <= 15 or 17 <= q <= 24)
        op = registers[q-8]+"+" if q < 16 else registers[q-17]+"-"
        if dest != -1 and graph[dest][0] == op:
            assert tape == window(addr[dest])
            break
        assert op in ("O-","C-","L-") and op[0] not in may
        counts[op] += 1
        q,h = 26,0
    else:
        raise AssertionError("Exceeded routing bound")
    counts["span"] = max(counts["span"],moves)

route(127,39,window(342),2855,set("SRCW"))
for i,(op,edges) in graph.items():
    r = op[0]
    if len(edges) == 2:
        assert r in mask[i]
    for branch,dest in enumerate(edges):
        after = mask[i]-{r} if branch else mask[i]|{r}
        route(25+branch,0,window(addr[i]),dest,after)
assert mask[2887] >= {"W","S"} and graph[2887][1][0] == 2886
assert counts == dict(phases=4266,halt=1,span=333,**{"O-":3,"C-":2,"L-":43})
print("Checked every incoming window route",dict(counts))

if len(sys.argv) > 3:
    paper = Path(sys.argv[3]).read_text(encoding="utf-8")
    def literal(label):
        return paper.split("% begin "+label+"\n\\begin{verbatim}\n",1)[1].split("\n\\end{verbatim}",1)[0].splitlines()
    assert literal("program") == word
    found = {}
    for line in literal("table")[1:]:
        fields = line.split()
        assert len(fields)%3 == 0
        for j in range(0,len(fields),3):
            state = int(fields[j])
            for b in (0,1):
                cell = fields[j+b+1]
                d = 162 if cell[2:] == "H" else int(cell[2:])
                assert cell[1] in "LR" and (state,b) not in found
                found[state,b] = (int(cell[0]),1 if cell[1] == "R" else -1,d)
    assert found == tm
    print("Both literal appendices match all program letters and transitions.")
print("Finite replay complete. No unbounded theorem is checked by this script.")
