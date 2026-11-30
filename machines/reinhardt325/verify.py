"""Check the published R325 package. Run with Python 3.11 or later."""
import hashlib
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def main():
    for line in (HERE / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, filename = line.split("  ", 1)
        path = (HERE / filename).resolve()
        if not path.is_relative_to(HERE) or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Checksum mismatch: {filename}")
    for script, options in [
        (HERE / "check_source.py", []),
        (HERE / "physical.py", ["--mutation-test"]),
        (HERE / "search" / "check.py", ["--mutation-test"]),
    ]:
        subprocess.run([sys.executable, "-IB", str(script), *options], cwd=HERE, check=True)
    print("R325 package hashes, source comparison, physical replay, and SAT witness passed.")


if __name__ == "__main__":
    main()
