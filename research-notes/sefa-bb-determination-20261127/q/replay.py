from pathlib import Path
from subprocess import run
import hashlib
import sys

root = Path(__file__).resolve().parent
commands = [
    ("q105611-b-sh-20261127", [sys.executable, "-B", "reproduce.py", "--full"]),
    ("b-bb100000-20261127", [sys.executable, "-B", "quotient_stack_program.py"]),
    ("b-bb100000-20261127", ["node", "build_q_small.mjs"]),
    ("b-champion-radius4", [sys.executable, "-B", "reduce.py"]),
    ("b-champion-radius4", [sys.executable, "-B", "verify.py"]),
    ("b-champion-radius4", [sys.executable, "-B", "check_corruptions.py"]),
]
for directory, command in commands:
    print(directory, *command, flush=True)
    run(command, cwd=root / directory, check=True)
expected = "4651035fa13d10c1c78c2c92989f5e2629ee4a633de9c8b7bc915b6eae70c8a5"
actual = hashlib.sha256((root / "b-champion-radius4/q75239.tm").read_bytes()).hexdigest()
if actual != expected:
    raise SystemExit("Final table digest differs")
print("PASS Q75239", actual)
