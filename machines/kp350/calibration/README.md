# KP350

The 350-state machine halts on the blank tape exactly when ordinary Kripke–Platek set theory with Infinity has a first-order proof of contradiction, on the paper calibration in this package. EFA plus ordinary Con(KP) proves that KP has no proof assigning any numeral to the step-count \(BB(350)\). The interior proof-search implication is proved in KP. The hash, counts and gate parser are executable checks; no end-to-end Lean theorem for this table is claimed.

| File | Contents |
|---|---|
| [THEOREM.md](THEOREM.md) | Source/physical witness extraction, command-by-command reverse compilation, retained-store scheduler, EFA resource bounds, and uniform numerical independence |
| [CALCULUS.md](CALCULUS.md) | Total interpretation of every raw code, guarded axiom projections, logical completeness, bounded-scheme proof printer |
| [SET-BASIS.md](SET-BASIS.md) | Reduction between the gate's set axioms and ordinary KP, including serial-to-inductive Infinity |
| [kp350.tm](kp350.tm) | Frozen literal transition table |
| [gate.json](gate.json) | Ordered fourteen-row axiom bundle and the 573-operation arithmetic gate |
| [physical-check.json](physical-check.json) | Literal count, hash, 433-state raw count, window and startup receipts |
| [check_source.py](check_source.py) | Independent reconstruction of the gate, four rewritten heads, and table-format validation |
| [raw_codes.py](raw_codes.py) | Independent total arithmetic decoder and bounded-syntax tests |
| [SHA256SUMS.txt](SHA256SUMS.txt) | Frozen package fingerprints |

Run `python -B check_source.py` and `python -B raw_codes.py` from this directory. The first verifies all 700 transitions and the literal SHA-256 `c556dd77c88f99e1a28b834ca1973fbf7ab15da861036cdc965c6b36ba13dd04`, reconstructs every projection from first-order constructors, and checks the entire gate word. The second exhaustively decodes the first 100,000 raw codes and checks 20,000 further guarded-Horn, self-bound, and fresh-name padding cases. The physical release companion contains the source dispatch compiler, raw table, covered rows and quotient projection for independent replay of the 16,258 decoder/return windows, 731 transition equations and 44,269-step blank startup.

The four affected generic heads originally occupied operations 75–163 of Chang's numerical AX constructor. The KP350 construction emits a 98-operation replacement there. The guarded gate replaces original operations 164–304. The other commands and stack order are unchanged. The abstract logical and low-level command lemmas used as templates can be checked at their pinned donor revision. [Chang's ZF192 source](https://github.com/jamesyc/BusyBeaver/tree/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/ZF192/Support/ZF192Support)

