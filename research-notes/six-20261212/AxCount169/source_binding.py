"""Reconstruct the emitter and check its instruction graph against the archive.

The only inputs read from the December 2 ZIP are data. No archive code runs.
"""
from collections import Counter
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ARCHIVE = "NF_AxCount_170_Verification_2026-12-02.zip"
ZIP_HASH = "252e28a8a59d7d24d864b379c4786fbd24128f7212636a30401b3a7c8bcd606d"
CONTEXT_HASH = "0c17f4275fa6595350fc13791eb8debac31feaef6b0e58ca443c5906ba0a33fd"
ORIGINAL_HASH = "222bb33545c28307c2a358760ed9857f6897d43ef1bae010919a0abca7e2b8f4"
SOURCE_HASH = "3996f21bd7b1d3fd7dda2285e1e0d7603ba245b3237ba86990be620b3f93a7ab"
OLD_TABLE = "d6d410ddbe5e8f9c286a2c3f98792aaf5e4587b9aee7127f0a8528f3733488bd"
PREFIX = "0110101011110101100"
LAYOUT = (
    "(Z((((+((B(*+))(C(*+))))Z)((((+(C(*+)))(((Z(*+))(C(*+)))*))Z)(++)))"
    "((((+(A(*+)))((B(*+))(C(*+))))((A(C(C(*+))))((((+(*+))((B(C(*+)))*))"
    "((((+(*+))(A(C(*+))))((B(A(*+)))((B(C(*+)))((*+)*))))((B(A(*+)))(A(C(*+))))))"
    "((B(C(*+)))((*+)*)))))(((Z(C(C(*+))))(+(*+)))((B(*+))(C(*+)))))))"
)
OLD_GUARD = "Z+B*+BBC*+*+Z*+BC*+*+*"
NEW_GUARD = "Z+B*+C*+Z+C*+Z*+C*+*"
TAIL = ("A*+B*+C*+ACC*++*+BC*+*+*+"  # remainder of abstraction
        "AC*+BA*+BC*+*+*BA*+AC*+BC*+*+*"  # two congruences
        "ZCC*++*+B*+C*+")  # start of marker
OLD_WORD = OLD_GUARD + "Z+Z*+" + TAIL
NEW_WORD = NEW_GUARD + "Z+++" + TAIL


def pinned(data, digest):
    assert sha256(data).hexdigest() == digest
    return data


def reference(path):
    with ZipFile(BytesIO(pinned(path.read_bytes(), ZIP_HASH))) as top:
        base = "NF_AxCount_170_Verification/"
        table = pinned(top.read(base + "machine/AxCount170.tm"), OLD_TABLE)
        parent = top.read(base + "parent/axcount171.zip")
    with ZipFile(BytesIO(parent)) as mid:
        ancestor = mid.read("NF_AxCount_171_Verification/parent/axcount173.zip")
    with ZipFile(BytesIO(ancestor)) as z:
        base = "NF_AxCount_173_Verification/"
        context = pinned(z.read(base + "program/source.sites.json"), CONTEXT_HASH)
        original = pinned(z.read(base + "anchors/original_source.sites.json"), ORIGINAL_HASH)
    return table, json.loads(context), json.loads(original)


class Program:
    """Decode the ordered prefix tree and all control destinations."""

    def __init__(self, rows):
        self.rows = rows
        lo, hi = {}, {}
        paths = [p for p, _, _ in rows]
        leaves = set(paths)
        assert sorted(leaves) == paths
        for pc, path in enumerate(paths):
            assert path and set(path) <= {"0", "1"}
            for i in range(len(path)+1):
                p = path[:i]
                lo.setdefault(p, pc)
                hi[p] = pc + 1
        for p in lo:
            if p in leaves:
                assert hi[p] == lo[p]+1
            else:
                assert hi[p+"0"] == lo[p+"1"]

        def up(p, digit, k):
            for _ in range(k):
                p = p[:p.rindex(digit)]
            return p

        self.kind, self.edges = [], []
        for pc, (p, op, reg) in enumerate(rows):
            after = (pc+1) % len(rows)
            if op == "CI":
                out = (after,)
            elif op in ("IC2", "IC3"):
                out = (lo[up(p, "1", int(op[2:])-1)],)
                op = "CI"
            elif op == "CD":
                out = (after, hi[p[:-1]] % len(rows) if p[-1] == "0" else None)
            elif op == "CL":
                op, out = "CD", (pc, after)
            elif op == "CC":
                op, out = "JUMP", (lo[up(p, "1", reg)],)
            elif op == "CB":
                op, out = "JUMP", (hi[up(p, "0", reg)] % len(rows),)
            else:
                assert op == "HALT"
                out = (None,)
            self.kind.append(op)
            self.edges.append(out)
        self.arith = [i for i, op in enumerate(self.kind) if op in ("CI", "CD")]
        self.max_rank = 0
        self.normal = [self.normalize(i) for i in range(len(rows))]

    def normalize(self, i):
        chain = set()
        while i is not None and self.kind[i] == "JUMP":
            assert i not in chain
            chain.add(i)
            i, = self.edges[i]
        self.max_rank = max(self.max_rank, len(chain))
        return i

    def contracted(self):
        indexed = {pc:i for i, pc in enumerate(self.arith)}

        def target(i):
            j = self.normalize(i)
            return None if j is None or self.kind[j] == "HALT" else indexed[j]

        return target(0), [(self.kind[i], self.rows[i][2],
                            tuple(target(j) for j in self.edges[i])) for i in self.arith]


def templates(rows):
    """One complete, unmodified subtree per token, before the edited region."""
    result = {}
    for ch, start, count in (("Z",296,14), ("C",310,19), ("*",348,20),
                             ("+",366,1), ("B",370,19), ("A",528,19)):
        block = rows[start:start+count]
        first, last = block[0][0], block[-1][0]
        common = next((i for i in range(min(len(first), len(last)))
                       if first[i] != last[i]), len(first))
        prefix = first[:common]
        assert [row for row in rows if row[0].startswith(prefix)] == block
        result[ch] = [(p[common:], op, r) for p, op, r in block]
    return result


def reconstruct(old, pieces):
    cursor = iter(LAYOUT)
    output, letters = [], []

    def visit(p):
        ch = next(cursor)
        if ch == "(":
            visit(p+"0")
            visit(p+"1")
            assert next(cursor) == ")"
        else:
            letters.append(ch)
            output.extend([[p+suffix, op, reg] for suffix, op, reg in pieces[ch]])

    visit(PREFIX)
    assert next(cursor, None) is None and "".join(letters) == NEW_WORD
    assert [i for i,(p,_,_) in enumerate(old) if p.startswith(PREFIX)] == list(range(667,1938))
    data = (json.dumps(old[:667] + output + old[1938:])+"\n").encode("ascii")
    assert data == (HERE/"source.sites.json").read_bytes()
    return json.loads(pinned(data, SOURCE_HASH))


def signature(program, start, length):
    """Local branches stay in the block or fall through its final boundary."""
    end = start + length
    result = []
    for i in range(start, end):
        assert all(j is not None and start <= j <= end for j in program.edges[i])
        result.append((program.kind[i], program.rows[i][2],
                       tuple(j-start for j in program.edges[i])))
    return result


def check_blocks(old, new, pieces):
    delta = len(new.rows) - len(old.rows)
    assert delta == -77
    refs = {ch:signature(old, pc, len(pieces[ch])) for ch, pc in
            zip("ZC*+BA", [296,310,348,366,370,528])}
    assert refs["+"] == [("CI",5,(1,))]
    for ch, reg in zip("ABC", [0,6,4]):
        assert refs[ch][:14] == refs["Z"]
        assert refs[ch][14:] == [("CD",reg,(15,17)), ("CI",3,(16,)),
                                  ("CI",5,(14,)), ("CD",3,(18,19)), ("CI",reg,(17,))]
    for prog, word, end in ((old, OLD_WORD, 1938), (new, NEW_WORD, 1861)):
        i = 667
        for ch in word:
            size = len(pieces[ch])
            assert signature(prog, i, size) == refs[ch]
            i += size
        assert i == end
        incoming = [(i, j) for i, ds in enumerate(prog.edges) if not 667 <= i < end
                    for j in ds if j is not None and 667 <= j < end]
        assert incoming == [(664, 667)]

    def rebase(i):
        if i is None or i <= 667:
            return i
        assert i >= 1938
        return i + delta

    for i, row in enumerate(old.rows):
        if not 667 <= i < 1938:
            j = rebase(i)
            assert new.rows[j] == row and old.kind[i] == new.kind[j]
            assert new.edges[j] == tuple(rebase(k) for k in old.edges[i])


def check_source(context, original):
    old, ancestor = Program(context), Program(original)
    assert (len(context), len(original), len(old.arith)) == (2609, 3397, 2346)
    assert old.contracted() == ancestor.contracted()
    pieces = templates(context)
    new = Program(reconstruct(context, pieces))
    check_blocks(old, new, pieces)
    assert len(new.rows) == 2532 and len(new.arith) == 2277
    return new, {
        "source_sha256": SOURCE_HASH, "source_sites": len(new.rows),
        "max_path": max(len(p) for p,_,_ in new.rows),
        "max_jump_rank": new.max_rank, "arithmetic_vertices": len(new.arith),
        "arithmetic_outcomes": sum(len(new.edges[i]) for i in new.arith),
        "old_guard": OLD_GUARD, "new_guard": NEW_GUARD,
        "old_region_tokens": len(OLD_WORD), "new_region_tokens": len(NEW_WORD),
        "new_token_counts": dict(Counter(NEW_WORD)),
        "unchanged_sites": len(context)-(1938-667),
        "old_arithmetic_vertices": len(old.arith)
    }

