# Two 216-state arithmetic gates and a 510-state set-theory gate

Two binary Turing machines search for contradictions using complemented adjunction (CADJ). Both have 216 working states. Their proof searches admit quantified lemmas. A separate 510-state machine implements six finite set-theory laws with ordinary equality. The smaller pointed-adjunction machines use a different gate and are documented [separately](../pointed-adjunction-20261128/README.md).

| Table | Gate | Emitted operations | Source sites | Decoder windows | Blank startup |
|---|---|---:|---:|---:|---:|
| [cadj216.tm](cadj216.tm) | Atomic vacuity for both relations and equality symmetry | 126 | 3,126 | 7,128 | 44,269 |
| [swapped216.tm](swapped216.tm) | Membership vacuity and equality with reversed arguments under a fresh quantifier | 108 | 2,956 | 6,740 | 44,269 |
| [sf510.native.tm](sf510.native.tm) | Six finite set laws with open equality rules | — | 15,415 | 19,795 warm register cases | 128,704 |

The CADJ rows use start 0 and halt 216. The SF machine has a native start directive naming state 74 and uses halt 254. Its 510 working states retain their original labels.

## Ordinary Robinson arithmetic

For each column x and point y, CADJ provides a column containing the complement of x together with y. One element outside its own column suffices to interpret ordinary adjunctive set theory. The interpretation uses a fixed seed as the empty object and reads membership as disagreement with its column. Complemented adjunction then implements both insertion and deletion of a single bit. Ordinary Q proofs translate through the interpretation of Q in adjunctive set theory. Fixed first-order translations preserve cuts and have elementary bounds in written proofs. The notes give an elementary arithmetic model and a second interpretation using direct adjunction and global irreflexivity. [Interpretation](interpretation.md) · [Damnjanović, Bulletin of Symbolic Logic (2017)](https://doi.org/10.1017/bsl.2017.30)

Raw numerical equality can depend on which labels occur in its atom. The first adapter converts the fixed CADJ gate to a pure-membership formula in which equality means agreement of incoming and outgoing incidences. In the second adapter a reversed equality atom under a fresh box supplies both directions of membership transport. Both arguments avoid specializing a formula that still contains the raw marker. Their ordinary-Q claims concern the proof calculus. A machine-specific elementary proof binding arbitrary proof packets to complete blank runs remains open. [Native transport](native-transport.md) · [Swapped equality under a fresh box](swapped-box.md)

## The six-law gate

SF510 prints the five finite set constructions and extensionality for nonempty sets. [The exact formulas](sf510.formulas.json) include the open reflexivity and transitivity clauses. A separate output supplies symmetry. The logical heads for the two membership positions use membership tag 5, leaving numerical code 1 as bottom. Saved register A lets the emitter compute the right operand of three repeated biconditionals once. The symbolic stack check restores A and the lower stack and returns the same formula. The source comparison checks 1,820 retained instruction successors and 13,595 inserted instruction successors. A blank trace reaches the first AX frame with head −2 and logical file [4,0,0,0,0,0,0,0,0]. Warm replay checks all 19,795 cases in at most 542 symbolic steps with one extra gap cell. The identification of ordinary finite set theory and its metatheoretic consistency strength requires a separate proof. [Source control](sf510-control.json) · [Runtime receipt](sf510-runtime.json)

## Replay

Use Python 3 with this repository's adjacent research-note directories available. The scripts take their paths from their own locations. Run these commands in this directory.

    python -B verify_cadj.py
    python -B verify_sf_source.py
    python -B verify_sf_machine.py --warm

The first script regenerates each CADJ formula, checks its postfix word, rebuilds the native decoder, checks its local execution windows and compares the folded table byte for byte. It also checks the folded branch projection and blank startup. The other scripts regenerate the SF source, check the shared emitters, and replay startup and all warm cases. Omitting --warm reruns startup alone.

