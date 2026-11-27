"""Print a finite payload on the archived Horn-DAG generator's literal transducer."""
from itertools import product
from pathlib import Path
from random import Random
import sys

ARCHIVE = Path(__file__).resolve().parent.parent / "consistency-calculus-20261119" / "q" / "astra62"
sys.path.insert(0, str(ARCHIVE))
from horn_blank import descriptor, reference


def encode(bits):
    if any(ch not in "01" for ch in bits):
        raise ValueError("payload must be binary")
    if not bits:
        return 0, 1, 1
    block_size = max(1, len(bits).bit_length() // 2)
    blocks = [bits[i:i + block_size] for i in range(0, len(bits), block_size)]
    width = max(1, (len(blocks) - 1).bit_length())
    state_ids = {"init": 0}
    transitions = {}

    def state(name):
        return state_ids.setdefault(name, len(state_ids))

    def put(name, bit, written, right, emitted, target):
        key = state(name), bit
        assert key not in transitions
        transitions[key] = written, right, emitted, state(target)

    def move(name, right, target):
        for bit in (0, 1):
            put(name, bit, bit, right, None, target)

    # Left marker and overflow sentinel, then width (tag, digit) cells and a right marker.
    put("init", 0, 1, 1, None, "sentinel")
    put("sentinel", 0, 1, 1, None, ("skip", 0))
    for i in range(2 * width):
        put(("skip", i), 0, 0, 1, None, ("skip", i + 1))
    put(("skip", 2 * width), 0, 1, 0, None, "reset-value")
    move("reset-value", 0, "reset-tag")
    put("reset-tag", 0, 0, 0, None, "reset-value")
    put("reset-tag", 1, 1, 1, None, "skip-sentinel")
    move("skip-sentinel", 1, ("tag", 1))

    # Heap indices 1..2^width-1 are internal nodes. Dispatch reads digits left to right.
    for node in range(1, 1 << width):
        put(("tag", node), 0, 0, 1, None, ("digit", node))
        for bit in (0, 1):
            child = 2 * node + bit
            head = "tag" if child < 1 << width else "leaf"
            put(("digit", node), bit, bit, 1, None, (head, child))
    for i, word in enumerate(blocks):
        put(("leaf", (1 << width) + i), 1, 1, 1, None, ("output", word))
    # Missing leaf transitions stop when the index is past the final partial block.
    for word in sorted({w[j:] for w in blocks for j in range(len(w))}):
        put(("output", word), 0, 0, 1, int(word[0]), ("output", word[1:]))
    put(("output", ""), 0, 0, 0, None, "scan-left")
    put("scan-left", 0, 0, 0, None, "scan-left")
    put("scan-left", 1, 1, 0, None, "increment")
    put("increment", 0, 1, 0, None, "reset-tag")
    put("increment", 1, 0, 0, None, "carry-tag")
    put("carry-tag", 0, 0, 0, None, "increment")
    # On total overflow the dummy 1 carries into the left marker; its row is disabled.
    states = len(state_ids)
    packed = descriptor(max(1, (states - 1).bit_length()), transitions)
    fuel = 20 + 8 * width + sum(12 + 8 * width + 2 * len(w) for w in blocks)
    return packed, states, fuel


def check():
    words = ["".join(bits) for size in range(9) for bits in product("01", repeat=size)]
    rng = Random(183)
    words += ["".join(rng.choice("01") for _ in range(n))
              for n in [9, 15, 16, 17, 31, 65, 127, 128, 129, 257, 511, 1024, 4097]]
    rows = []
    for word in words:
        packed, states, fuel = encode(word)
        assert reference(packed, fuel) == int("1" + word, 2)
        if len(word) >= 127:
            rows.append((len(word), states, packed.bit_length(), fuel))
    print(f"{len(words)} archived-transducer output checks passed")
    print("payload_bits, generator_states, descriptor_bits, fuel_bound")
    for row in rows:
        print(*row, sep=", ")


if __name__ == "__main__":
    check()
