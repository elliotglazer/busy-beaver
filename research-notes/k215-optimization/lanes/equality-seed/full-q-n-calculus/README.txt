FULL-Q EPSILON RESEARCH HANDOFF
Written: 2026-11-13T06:06:54.788820+00:00

Result: a complete conventional equality-free epsilon refutation design,
with fixed-height forward proof translation and small executable checks.
No full M6 epsilon source or literal table has been produced. The bounded
source-cost screen is negative against the existing full-Q223 architecture.
Keep the mathematics; park full lowering unless a substantially more shared
walker architecture becomes available.

MATHEMATICAL CORE
- Full N with logical identity is first translated to an E-predicate theory
  with equivalence and B congruence. Quotient BEFORE epsilon embedding.
  No epsilon equality or extensionality axiom is silently added.
- Seven algebraic N families suffice: N1, N2forward, N2left, diagonal,
  common-origin, Bleft and Bright. Diagonal/N2forward/N1 derive reflexivity;
  common-origin gives symmetry/transitivity; diagonal+Bright gives N2right.
- Add one scoped epsilon critical family. This retains full first-order
  proof strength without an epsilon-elimination/Herbrand expansion.
- A native EFQ row is unnecessary: j(A)=((A->F)->F), with fixed K/S/MP
  lift and MP-transfer templates; j(EFQ_A) is exactly Peirce(F,A).
- Recompile native dominated-rho8 leaves AFTER substitutions. Numerical
  domination is not assumed invariant under recoding or GEN substitution.
- GEN may copy the entire preceding proof, including nested EPS matrices.
  Explicit bounds: line count <=C*2^N, decoded proof size E2(poly(N)),
  numerical bitlength E3(poly(N)), raw numerical code E4(poly(N)).
  Actual source execution/scheduling overhead is still a separate obligation.
- For the exact arithmetic codec, opening Inst(A,t)=p(t) is a polynomial
  with nonnegative integer coefficients. Replaced Bound leaves are >=m,
  so p(m)<=A and degree p<=log_m A. Hence output bitlength is
  O(log(A+2)*(1+log(t+2))). This is the important local Omega1-sized bound.

EXPLICIT CHECKS
1. epsilon_codec.py/json: original four-tag locally nameless codec,
   4096 raw roundtrips, 26624 opening cases, 1500 finite-structure critical
   checks, plus truth/scope controls. Semantic structures need not model N;
   the checks validate substitution/critical validity only.
2. n_basis_check.py/json: exact AX/MP derivations of reflexivity (5 lines),
   symmetry (9), transitivity (13), and N2right (15), with four negative
   controls. Conditional derivations use ordinary implication deduction.
3. friedman_templates.py/json: closed K/S/MP certificate generator/checker;
   lift 23 lines, MP-transfer 125, identity 5. No tautology oracle.
4. epsilon_gen.py/json: 2000 close/open=free-substitution cases, 2000 nested
   epsilon substitution semantic checks, 2000 critical-stability checks.
5. epsilon_closed.py/json: removes machine free variables, with 4096 raw
   roundtrips, 2500 scoped explicit-stack/semantic checks, 16384 automatic
   witness-closing checks. Full eight-family emitter is executable in Python.
   It is not M6 or a kernel proof.

COST-DRIVEN CODEC REFINEMENTS
Free-variable tags are unnecessary in the final machine: build the full
finite epsilon refutation externally, substitute0 for every remaining free
variable throughout it, and only then compile numeric/native logical leaves.
This preserves all N and critical instances and a closed contradiction.

The tested closed Python codec is
  formula: True0, F1, I=2P, E=2P+3;
  term: 0, B=2P+2, EPS=4A+1, Bound=4k+3.
It has no free-variable branch. All scope comparisons remain mandatory.

A useful alternative to a separate witness-closure checker is one opening
pass OpenTerm(t,0): it either rejects an index above its single ambient
binder or returns a closed term t0. Every already-closed t is fixed. Use t0
as the critical witness. Thus the same routine can handle all three passes:
clean t with0; open A with t0; open A with EPS(A). This is exactly the
critical_clean variant, with correctness/scope checks retained.

The final source-only sharing probe has
  term constants0/1; B=2P+3 (same numeric macro as predicate E);
  EPS=4A+2; Bound=4k+4.
The second constant is a harmless auxiliary constant, interpretable as0.
The E/B binary branch is identical in both modes, saving decoder and emitter
code. Its exact numeric decoder is checked, but this particular codec has
not yet been substituted into the full eight-family Python prototype.

BOUNDED REAL-SOURCE SCREENS
                                  N7 source   decoder   structural union
 B=2P+2, EPS=4A+1, Bound=4k+3       184 DAG      66 DAG     231 DAG
 B=E=2P+3, EPS=4A+2, Bound=4k+4     176 DAG      58 DAG     215 DAG

Both source screens use actual M6 CI/CD/CB/CC instructions. Each numeric
decoder passes1026 complete-register checks; the original unpair/halving
helpers pass418 additional checks. Bounded layout takes about1.5 seconds.

The structural union is formed only to count shared subtrees. It is not an
integrated control-flow program, literal state count, or lower bound. Its
zero-run7 is another reason it is not a candidate. Both screens OMIT the
critical walker control, continuation stack, depth comparisons, reconstruction
and calls. They must never be presented as complete proof-search machines.
Their mathematical meaning is only a cost screen for whether implementing
those missing pieces is likely to beat the existing full-Q203-DAG/223-state
architecture. This straightforward route currently looks uncompetitive.

Reproduce using the project's Python with -B:
 epsilon_codec.py
 n_basis_check.py
 friedman_templates.py
 epsilon_gen.py
 epsilon_closed.py
 epsilon_source_screen.py
 epsilon_shared_screen.py
No heavyweight build, accepted table, old formal proof, or frozen endpoint
has been changed.
