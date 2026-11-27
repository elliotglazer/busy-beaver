# PRA243 candidate 0.1

We study the archived 243-working-state binary machine in native/machine.tm, SHA-256 1a6dfa35fc90332e7044f9f524ec2711928eb9f65aae6d4f06b2bf3d5f2d532d. The tape is bi-infinite and initially all zero; the head and start control are zero. There is one other terminal control, 243. The manuscript gives an authored, independently unreviewed paper proof in first-order primitive recursive arithmetic of Nonhalt(M) iff ordinary syntactic Con(PRA). It counts every physical transition in a finite halting witness.

The original register sites and literal tables were recovered unchanged from the archived emitter-sharing/pra-next/pra243-S-L experiment. The new work supplies ordinary first-order and command witness transformations, the three standalone finite-binding verifiers, the literal-time bound, and a combined paper. The five unchanged source artifacts are in native/. The 10,832-state earlier direct-search manuscript remains an independent frozen baseline.

Read protocol-a-candidate/pra243.tex or its PDF for the argument. Run the following commands here with assertions enabled:

    python -B check_seeds.py
    node register_check.cjs
    python -B literal_check.py
    python -B negative_controls.py

No third-party runtime packages or old theorem repository are required for the replay. To rebuild the TeX from its drafting inputs in the archived project layout, run python -B protocol-a-candidate/build_paper.py. Compile pra243.tex twice with pdflatex in its own directory. A standalone copy of the generated TeX compiles without all the drafting inputs. Code, data, receipts and manuscript pins are in MANIFEST.json. Each verifier has finite scope. The unbounded implication in each direction is the mathematical argument in the manuscript, subject to independent review.

The public research protocol is edition 2 at elliotglazer/protocols commit 9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb. Preparation is for a privately archived candidate. This version has no assigned publication tag.
