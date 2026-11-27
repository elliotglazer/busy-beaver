C0: a verified 198-state machine and its consistency bounds
11 November 2026

RESULT

The supplied binary Turing machine has 198 nonhalting working states and
396 transition rows, improving the previous verified C0 table by one state.
Its alphabet is {0,1}, the initial tape is entirely 0, the tape is unbounded
in both directions, every move is L or R, and the initial state is k:64.
The separate outcome halt is not counted as a working state.

Table: machines/C0_198.tm
SHA-256:
b21c81769ecd3e0a99bfaa6af3cd9c645e6e1d5c076e9002489c2ef641f490bf

The mathematical results are:

  M198 halts on the blank tape iff C0 is inconsistent;
  Con(NF) => M198 does not halt => Con(NFU + Infinity).

No NF--Mac Lane equiconsistency hypothesis is used. The rightmost implication
does not assume the leftmost premise. The proofs are conventional mathematical
arguments in ZF, with explicit unbounded inductions and replayable finite
certificates. This checkpoint does not claim a new end-to-end Lean or PA
formalization, nor a lower bound ruling out smaller machines.

EXACT C0

Use classical first-order logic with ordinary equality, total binary
application (left associative), an external unary operation K, and constants
B, R, q. Universally close the following axioms:

  K(a)b = a
  Babc = a(K(c))(bc)
  ab = b  => qab = B
  ab != b => qab = R
  (forall x, ax = bx) => a = b
  B != R

The additional Coding axiom q(Ra)=q(Rb) => a=b is absent. The machine searches
exactly this unrestricted C0 theory. It does not assume R=BB or R=K(B).
The latter equation is satisfied by the particular interpretation used for
the NF upper bound, which is sufficient for that implication.

SECOND INDEPENDENT 198-STATE CONSTRUCTION

The additional file machines/C0_198_direct.tm reduces the sealed 199 table
directly, with its source unchanged. Its SHA-256 is
c52925d27d1ea75fcc64922c844b45f61f3b157fbcfd502693ed822d510b470a.
It deletes d:154 and changes only two surviving rows. Four complete local
identities give equivalence on every initial binary tape; the independent
whole blank initializer reaches the old seed after 65,209 steps. Appendix A
of the report supplies this shorter proof route. Both 198 tables satisfy
the stated halting calibration and consistency bounds. The primary table
above is retained unchanged.

WHAT CHANGED

The source reassociates the repeated three-instruction fragment

  ((CI(1), CI(1)), CC(2)) -> (CI(1), (CI(1), CC(3))).

Both sources have 3,194 leaves. All register effects and guarded successors
are identical, even though 159 paths and 53 continuation depths change.
The new representation creates a further decoder-sharing opportunity.

The literal construction is:
  equivalent-source compilation: 201 states
  existing five-word decoder fold: 200 states
  new four-word decoder fold: 199 states
  existing uniform scanner fold: 198 states.

The new fold shares a:CI:5 with d:77. The preceding tape cells distinguish
their callers (10 versus 1). Four whole-tape identities, taking 3 or 5 new
steps in place of one old step, prove the sharing correct. The decoder
folds preserve all initial tapes from their stated start. The overall
calibration and the scanner reduction use their stated source/frame and
blank-initialization invariants; they are not arbitrary-tape equivalences
between the old sealed M199 and the final M198.

PROOFS AND FILES

  C0_198_proofs_2026-11-11.pdf
    The complete mathematical report: exact axioms, restricted abstraction,
    characteristic functions, the NF upper interpretation, the internal
    Infinity argument, ground/source/runtime calibration, and the new fold.

  proof/
    LaTeX source and PDF. With an ordinary TeX Live installation, build
    C0_machine_and_consistency_bounds_2026-11-11.tex using pdflatex twice.

  source/raw201/
    New exact source, its generic and compiled binary tables, and the saved
    source-transformation/compilation receipt. These are checked anew.

  research/ground_agent/
    Recovered 3,728-node restricted-logic certificate and frozen independent
    checker; all original helper/kernel proof dependencies; independent
    literal endpoint and four-word audits. Large recovery scratch archives
    are intentionally unnecessary and are not included.

  research/decoder_agent/
    The exact intermediate/final tables, local fold checker, full runtime
    replay, and the readable proof of the new reduction.

  research/infinity_agent/ and research/upper_agent/
    Independent mathematical proofs and critical reviews. The latter also
    contains a 12-element countermodel showing why deleting function-slot
    congruence from the explicit-R ground predicate calculus is unsound.
    This countermodel is not an ordinary-equality model of C0.

  dependencies/
    The complete pinned prior checkpoint, preserving the compiler/runtime
    chain. No network download is required for the replay.

  validation/
    Fresh independent compilation, logical, helper, kernel, fold, and blank
    initialization receipts, with their execution logs.

REPRODUCE

From this extracted directory, run with ordinary Python 3:

  python3 replay.py --output-root /path/to/a/replay-output-directory

The driver verifies MANIFEST.sha256 when present. It safely extracts the
pinned dependency, reruns its complete Round6/Round5/Round4 foundation,
recompiles both raw201 tables byte-for-byte, reconstructs both decoder folds
and the scanner reduction, and repeats the independent proof certificates.
It writes only to a new run directory under the supplied output location.
It needs no network. The fresh recorded replay took approximately 178 seconds
in the research environment; runtime on another computer may differ.

The final replay_receipt.json must report passed=true, states=198, the table
digest above, and blank_steps=65181. That blank run reaches the entire sound
canonical tape, not just a matching decoded register tuple. The 150 tested
continuation boundaries are supplemental tests, not the justification for
unbounded simulation. Fourteen unsupported unrestricted raw-return inputs
remain explicitly recorded as negative tests outside the producer invariant.

The heuristic searches are preserved separately and are not rerun by the
default proof replay. Their negative results concern only the tested
transformation families and bounds.
