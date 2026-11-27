# Applications, inputs and reproduction

The self-contained TeX prints the ordinary theory and all 62 certificate clauses in full. The claim uses no external consistency, soundness, universality or cut-elimination theorem. The two relevant encodings are the ordinary syntactic proof list and the ground prefix-tree certificate; they are connected by explicit witness-producing primitive recursion. The compiler application uses one flat binary tape and counts its complete loader.

| Application | Source input | Proof or computational check |
| --- | --- | --- |
| Ordinary refutations to ground certificates, and back | rules.py, exact tag indices 1–32 and 62 ordered clauses | The paper checks sorting, all arities, substitution under binders, logical and arithmetic axioms, and full induction; syntax_controls.py constructs and checks nine proof fixtures |
| Ground certificates to finite scripts, and back | export_rom.py, rom/spec.json, rom/stored.mjs | Preorder enumeration, exact argument order and pending-goal invariant; rom/verify-semantics.mjs independently decodes every clause record, runs the actual VM and rejects changed or truncated proofs |
| VM to four-symbol Turing tape | rom/table.mjs, wideMachine | Arbitrary finite stack-frame proof covers rightward carry, leftward deletion, delimiters and return guard; 1,045 additional finite vector examples |
| Four-symbol to binary and state sharing | rom/table.mjs, rom/check-core.mjs | 38,624 local windows, with an explicit read-head bound; full row map to 9,016 reachable working controls; write, target and direction mutations checked |
| Blank initialization | rom/stored.mjs, blockLoader; rom/build.mjs | All 2,394,239 startup steps, complete ROM image, right exterior and left guard; premature entry and altered initialized bit are rejected |
| Literal flat histories and internal base | ROM-PROOF.md and full manuscript | PR bounds on all earlier candidates, trial data, loop lengths, physical steps and history size; reverse extraction from any checked history, with Boolean prefix invariants |
| Direct lower implementation cost | build.py, layout.py, rom/build.mjs | 435,727 inlined, 431,293 relaid, 12,548 packed ROM and 10,832 uncompressed ROM; tables and receipts retained |
| Scope of older sources | INVENTORY.md; research/HERBRAND-PRA.md | Historical 243-state comparison and separate constructive ground-extraction lemma; neither is an input to the 10,832-state theorem |

## Replay

From this project directory with Python 3.11+ and Node.js:

    python -B export_rom.py
    python -B syntax_controls.py
    node rom/build.mjs
    node rom/verify-semantics.mjs
    node rom/verify-mutations.mjs

The first two commands serialize the exact token grammar and positive test scripts. The builder emits both ROM tables and their step/count receipts. The verifier checks all ground records and nine full proof fixtures plus their falsity-target and truncated-script controls. The final command mutates the computational inputs without relying on a hash mismatch.

To rebuild the earlier inlined baselines:

    python -B build.py
    python -B layout.py
    python -B verify.py

To regenerate the standalone manuscript after an intentional proof-source revision:

    python -B make_tex.py
    pdflatex -interaction=nonstopmode -halt-on-error pra10832.tex
    pdflatex -interaction=nonstopmode -halt-on-error pra10832.tex

The Zermelo lane supplied the shared ROM interpreter, packed initializer, four-symbol compiler and binary backend from z-champion-20261127/{stored,table,verify}.mjs. In this project their exact applicable code is checked in under rom/. The front end consumes unabridged prefix-tree token arrays from rules.py. The table argument is reproduced here, including the complete frame property and the machine-specific finite checks. External project repository identifiers do not serve as a theorem premise. Root-level review documents and their input pins are kept at ../direct-theory-review-20261127/.
