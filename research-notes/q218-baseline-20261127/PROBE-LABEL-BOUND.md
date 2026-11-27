# Exact probe label collection

27 November 2026. Binding clarification for the pinned
BOUNDED-FORWARD-SCHEDULER-v2.md, SHA256
fbd3b4d3bbd3f44cd565e8d32e38de54a05edf13d642e4a905028c374973afa7.
The v2 file is unchanged.

Define R_lab(p) to be the union of:
1. Every occurring VARIABLE LABEL in every fully expanded ordinary formula
   of the completed plan, including both operands of every Bridge;
2. all ordinary UI/GEN annotation labels and active source argument/output
   tuples used by those plans;
3. the fixed supplier source reserve labels;
4. the explicitly declared computed native CADJ binder labels
   u=I(b,c)+1 and z=u+2 at every source CADJ call.

Include a=1 for a nonempty set. Set q=1+max R_lab(p).

A complete raw formula number is NOT inserted into R_lab merely because it
encodes a formula. Parse that formula and collect its object-variable labels.
A formula number counts only if a source contract explicitly uses it AS an
object-variable label. The finite CADJ reservations above are the declared
source occurrences of computed numeric labels. Internal formula-code labels
used later inside fixed native library expansions are not source labels and
never reenter R_lab or subsequent semantic fresh-name allocation.

This resolves the phrase 'every ordinary formula/annotation/active label' in
root-composition-v2 section3. The operative modular source contract is the
functional compiler section4: q is above ALL THEIR LABELS, annotations and
declared native source reserve. It accepts any probe satisfying that contract.
The new compiler does not preserve an unnecessarily stronger historical choice
that includes all raw formula numerals.

Initial labels and canonical coordinates have O(n+C) bits. Registry output
labels add only a polynomial-size index schedule above their maximum. Local
semantic binder freshening scans only the actual semantic inputs and endpoints.
The declared CADJ u,z expressions have fixed constructor depth in b,c, so their
bit lengths remain O(n+C). Finite supplier constants are absorbed into C.
Consequently q has O(n+C) bits, as used in the v2 endpoint/native-field bounds.

The post-q native helper computations may contain O(n^3)-bit private formula
codes used as labels in fixed L99 expressions. They are governed by the local
guard proofs and fixed expression depth. They are not added back to source
reserves. Thus they do not invalidate the O(n+C) semantic-label or O(n^3)
native-field bounds.

This is a binding/resource clarification, not a new machine or search result.
