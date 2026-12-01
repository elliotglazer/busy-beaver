"""Compare two leanexport 3.1 declaration streams in the same traversal order."""
import json
import sys
from itertools import zip_longest

NAME_FIELDS = {"name", "ctor", "induct", "typeName", "param"}
NAME_LISTS = {"levelParams", "all", "ctors"}


def records(path):
    names = {0: ()}

    def resolve(x, parent=""):
        if isinstance(x, list):
            return [resolve(v, parent) for v in x]
        if not isinstance(x, dict):
            return x
        result = {}
        for key, val in x.items():
            if key == "name" and parent in {"lam", "forallE", "letE"}:
                # Bound variables in bodies are de Bruijn indices.
                continue
            if key in NAME_FIELDS and isinstance(val, int):
                result[key] = names[val]
            elif key in NAME_LISTS and all(isinstance(i, int) for i in val):
                result[key] = [names[i] for i in val]
            else:
                result[key] = resolve(val, key)
        return result

    with open(path, encoding="utf-8") as stream:
        for line in stream:
            rec = json.loads(line)
            if "in" in rec:
                if "str" in rec:
                    part = rec["str"]
                    suffix = part["str"]
                else:
                    part = rec["num"]
                    suffix = part["i"]
                names[rec["in"]] = names[part["pre"]] + (suffix,)
            else:
                yield resolve(rec)


def main():
    n = 0
    for n, (lhs, rhs) in enumerate(zip_longest(records(sys.argv[1]), records(sys.argv[2])), 1):
        if lhs != rhs:
            raise SystemExit(f"Difference at record {n}: {str(lhs)[:320]} != {str(rhs)[:320]}")
    if n < 1:
        raise SystemExit("Empty exports")
    print(f"{n} identical records after resolving names and omitting bound-variable names.")


if __name__ == "__main__":
    main()
