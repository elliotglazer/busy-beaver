"""Audit the instruction order and all continuations independently of the splice compiler."""
from collections import Counter
import grammar
from ports import bind, mapped, paths, pieces, ports, removed, S


def audit(native, events):
    heads = [op for head in native.heads(native.eq) for op in native.assemble(head)]
    words = [(75, 163, heads), (164, 304, native.gateword)]
    segments = []
    portmap = {op: values[0] for op, values in ports.items()}
    inc = bind[5]
    portmap["incT"] = (17, 5, mapped(inc[1]), mapped(inc[2]), paths[mapped(inc[1])], True)

    def visit(tree, address):
        if isinstance(tree, str):
            yield tree, address
        else:
            yield from visit(tree[0], address + "0")
            yield from visit(tree[1], address + "1")

    for begin, end, word in words:
        low, high = mapped(bind[begin][1]), mapped(bind[end][2])
        prefixes = pieces(low, high)
        trees = grammar.phrase_chunks(word, prefixes, 0)
        leaves = [leaf for tree, prefix in zip(trees, prefixes)
                  for leaf in visit(tree, prefix)]
        assert [op for op, _ in leaves] == word
        assert len(trees) == len(prefixes) and len(set(prefixes)) == len(prefixes)
        blocks = []
        for op, address in leaves:
            _, _, lo, hi, prefix, closed = portmap[op]
            assert closed
            active = [i for i in range(lo, hi) if i not in removed]
            assert active and all(paths[i].startswith(prefix) for i in active)
            blocks.append((hi, {i: address + paths[i][len(prefix):] for i in active}))
        segments.append((low, high, blocks))

    expected = {}
    record = Counter()
    def insert(addr, inst, destinations, category):
        assert addr not in expected
        expected[addr] = (inst, destinations)
        record[category] += len(destinations)

    def parts(index):
        cfg = S["cfg"][index]
        k = 1 if cfg[0] in ("jump", "halt") else 2
        return cfg[:k], cfg[k:]

    starts = {low: next(iter(blocks[0][1].values())) for low, _, blocks in segments}
    def outside(index):
        if index in starts:
            return starts[index]
        assert not any(lo < index < hi for lo, hi, _ in segments)
        assert index not in removed
        return paths[index]

    for i, (addr, _) in enumerate(S["sites"]):
        if i in removed or any(lo <= i < hi for lo, hi, _ in segments):
            continue
        inst, dests = parts(i)
        for j in dests:
            if j in starts:
                record["donor-to-graft"] += 1
        insert(addr, inst, [outside(j) for j in dests], "unchanged-source")
    for low, high, blocks in segments:
        for k, (end, addresses) in enumerate(blocks):
            if k + 1 < len(blocks):
                after = next(iter(blocks[k + 1][1].values()))
            else:
                after = outside(high)
            for i, addr in addresses.items():
                inst, dests = parts(i)
                new = []
                for j in dests:
                    if j == end:
                        new.append(after)
                        record["opcode-returns"] += 1
                        if k + 1 == len(blocks):
                            record["graft-final-returns"] += 1
                    else:
                        assert j in addresses
                        new.append(addresses[j])
                insert(addr, inst, new, "grafted-source")
    assert set(expected) == set(events)
    for p, value in expected.items():
        assert value == events[p], (p, value, events[p])
        assert all(j in expected for j in value[1])
    assert len(starts) == 2 and len(set(starts.values())) == 2
    return {"logicalHeadOperations": len(heads), "gateOperations": len(native.gateword),
            "literalSites": len(expected), "literalSuccessors": sum(len(d) for _, d in expected.values()),
            "graftEntries": starts, "edges": dict(record)}

