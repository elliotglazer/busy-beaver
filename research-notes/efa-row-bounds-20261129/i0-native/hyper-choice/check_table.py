"""Check the published I0-491 table without its generator or donor checkout."""
import hashlib
import json
from pathlib import Path


def main():
    folder = Path(__file__).resolve().parent
    table = (folder / "candidate.tm").read_bytes()
    digest = hashlib.sha256(table).hexdigest()
    expected = "aea6e1fb093b84d420f573a906df4e1f5848d140922000224d002c5b98c40bf8"
    receipt = json.loads((folder / "receipt.json").read_text())
    assert digest == expected == receipt["sha256"]
    rows = [line.split() for line in table.decode("ascii").splitlines()]
    assert len(rows) == receipt["rows"] == 982
    assert receipt["states"] == 491
    terminal = []
    for position, (state, read, write, move, target) in enumerate(rows):
        assert (int(state), int(read)) == divmod(position, 2)
        assert write in ("0", "1") and move in ("L", "R")
        assert 0 <= int(target) <= 491
        if int(target) == 491:
            terminal.append((state, read, write, move, target))
    assert len(terminal) == 1
    print("491 working states, 982 rows, single halt edge:", *terminal[0])
    print("SHA-256", digest)


if __name__ == "__main__":
    main()
