# Capture-safe instantiation without mutual recursion

27 November 2026. This extends the helper hierarchy in FOUR-COMPILER.md.
It is conditional on that hierarchy and its finite-template binding. It is
not a new machine, a state count, or a blank-search completeness result.

Let c be a positive native formula, let x,y be positive labels, and let
d=S(c,x,y) be the result of the specified capture-safe substitution algorithm.
The goal is a closed native derivation of Q(x,c) -> d. The equality x=y can
use the Four-based Self derivation directly. Below x and y are distinct.

1. Choose H above every label in c and d and above x,y. Compute the depth-indexed
   normal form c*=NF_H(c), together with the closed implication c -> c* supplied
   by the new normalization compiler. All binders of c* are H+depth, so none
   equals x or y. All free labels are unchanged.

2. The simple free substitution e=c*[y/x] is now free for x: no binder of c*
   can capture a newly introduced y. Apply the legal-substitution UI helper
   to obtain Q(x,c*) -> e. Apply GEN/H6 to the closed theorem c -> c*, obtaining
   Q(x,c) -> Q(x,c*), and compose. No generalization occurs under an open
   equality or other temporary hypothesis.

3. The formulas e and d have the same constructor shape and binding incidence.
   Normalization preserves all original binding links and free labels;
   capture-safe substitution preserves the bound links and changes precisely
   the originally free x operands to free y. Since every binder of c* avoids
   y, its simple substitution has exactly those same final links and labels.
   This is a finite-tree assertion, not a semantic truth or satisfaction claim.

4. Choose J above every label in e and d. Normalize both to depth-indexed
   binders J+depth. Their normal forms are literally identical by step3.
   Compose the closed normalization implications to obtain e -> d, then
   compose this with the result of step2. The endpoint is the requested
   Q(x,c) -> S(c,x,y), for the original specified substitution policy.

This uses three normalization passes and one legal-UI pass. All formulas have
the same tree shape, so the helper call count is O(n^2), where n is the input
syntax and label bit length. Fresh bases are obtained by bounded maximum
scans. The exact source substitution may create at most one new label at each
binder; its maximum label grows by at most the node count under the stated
1+maximum fresh policy. The two normalization bases add only another linear
number of labels. Closed prior derivations are retained by row reference.

The fixed equality-neighborhood expansion used by the retained relational
compiler is compatible with this argument: its Eq macro has29 constructor
occurrences, preserves free labels, and inserts only local probe binders. The
probe must avoid labels in BOTH the source input and its substitution output.
The retained source-substitution-neighborhood-binding-proof.txt proves this
binding-incidence comparison, including that output exclusion. It is a
structural lemma and does not rely on the old numeric pairing's depth bound.

The order of dependencies remains acyclic:

    fixed templates -> Vac/legal Tr -> legal UI -> fresh Alpha -> Norm
                    -> arbitrary capture-safe UI.

In particular arbitrary capture-safe UI is not called while constructing
fresh Alpha or Norm. This avoids reinstating the old exponential VTA call
recurrence. The full ordinary-Q functional compiler, the finite guard replay,
the binary-tape implementation, and polynomial blank-search coverage remain
separate obligations.
