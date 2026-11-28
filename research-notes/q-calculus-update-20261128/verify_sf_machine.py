"""Replay SF510 blank startup, optionally also all 19,795 symbolic warm cases."""
import argparse
import json
import runpy
import sys
import tempfile
from pathlib import Path
from sf_backend import HERE, LANES


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--warm", action="store_true")
    args = parser.parse_args()
    source = HERE / "sf510.sites.json"
    table = HERE / "sf510.native.tm"
    checker = LANES / "q-machine" / "viable-alternative" / "check_q218_startup.py"
    with tempfile.TemporaryDirectory() as name:
        out = Path(name) / "startup.json"
        program = checker.read_text().replace("source=HERE/'q219-bundle-TEM.sites.json'", "source=source")
        program = program.replace("table_path=HERE/'allocation-q219-bundle-first-TEM/candidate.native.tm'", "table_path=table_path")
        program = program.replace("HERE/'allocation-q219-bundle-first-TEM/startup.json'", "out")
        exec(compile(program, str(checker), "exec"), dict(__file__=str(checker), __name__="__main__", source=source, table_path=table, out=out))
        assert json.loads(out.read_text()) == json.loads((HERE / "sf510-startup.json").read_text())
        if args.warm:
            out = Path(name) / "warm.json"
            checker = LANES / "pra-machine" / "check_pra_runtime64.py"
            sys.argv = [str(checker), "--source", str(source), "--table", str(table), "--output", str(out), "--limit", "10000"]
            runpy.run_path(str(checker), run_name="__main__")
            actual = json.loads(out.read_text())
            saved = json.loads((HERE / "sf510-runtime.json").read_text())
            for field in ("source", "table", "seconds"):
                actual.pop(field)
                saved.pop(field)
            assert actual == saved


if __name__ == "__main__":
    main()
