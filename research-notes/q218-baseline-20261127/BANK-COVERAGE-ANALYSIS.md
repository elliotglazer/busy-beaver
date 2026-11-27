# Addressable theorem banks and blank-search coverage

27 November 2026. Independent analysis of the current theorem-bank interface.
This note leaves the pinned supplied-proof compiler unchanged.

Reviewed source files are theorem_bank.py, delta_codec.py and live_interface.py
in the sibling q218-interface-20261127 directory. The analysis below refers to
the unseeded phases/explore interface read on this date. The proposed initial
finite-domain Horn closure is identified separately.

## What the actual cost counts

A local state is (base,marks). Its cost is exactly

  len(delta_codec.encode(base)) + len(marks)
    + sum(2*bitlength(j+1)-1 for marked dictionary IDs j).

Thus an unmarked object costs its base encoding plus one mark bit. A marked
object pays that bit and its full global ID. Only currently live marked slots
are charged. Imports already forgotten do not accumulate in the local wire.
The global dictionary and previously certified theorem-root bank are shared
deterministic phase data.

The current code preserves this distinction. import j opens the fixed
dictionary object with opaque local children and certified ID j. Pattern
matching follows its exact global children. mark can certify an anonymous
object only when every visible child is already marked and the exact tagged
tuple occurs in the dictionary. Anonymous/global equality is never guessed.
hyp imports a theorem only when its ID is in the prior certified bank.

These rules permit deep dictionary formulas to have short local addresses.
A bound on local wire bits therefore does not imply a bound of the same order
on logical formula depth. No earlier shallow-rank obstruction is being applied
to this interface.

## Live-cell width is not bit width

Let the dictionary have K entries and consider k simultaneously live distinct
IDs, all in its upper half. The actual codec spends at least

  2k floor(log2(K/2))

bits on their markers and IDs, before the base wire is counted.

If K is polynomial in n and k grows proportionally to log n, this can be
Omega((log n)^2), not O(log n). Replacing gamma by an optimal code does not
remove the worst-case distinction. There are binomial(K,k) possible unordered
k-element sets, so a lossless encoding of every such choice needs at least

  log2 binomial(K,k) >= k log2(K/k)

bits in the worst case. When K=n^d and k=c log n this is quadratic in log n
up to the lower-order log n log log n term.

This is an obstruction to a particular inference: a logarithmic number of
arbitrary simultaneously live packets is not enough to establish the required
logarithmic wire cap. It is not an impossibility theorem for theorem banks.
It does not charge all imports over a long computation at once.

A sufficient local bound is weighted:

  base-wire bits + number of slots
    + sum gamma_bits(j) over live marked slots <= C log(n+2).

For example, a fixed number b of named ports, IDs below n^d, and at most
a log(n+2) anonymous base-wire bits fit a constant times log(n+2) cap.
The same holds for more ports when their actual address lengths have a
logarithmic total. A cell-count claim needs this additional calculation.

The weakening/reuse family in theorem_bank_checks.py has at most four marked
objects live in its largest displayed module and a fixed number of anonymous
objects/facts. Its dictionary has O(depth) entries. It therefore has
O(log(depth+2)) wire cost even as theorem formulas become arbitrarily deep.
The positive example is real and is consistent with the worst-case ID bound.

## Conditional saturation theorem

Fix constants C,d and a family of canonical dictionaries D_m. Assume:

1. D_m is generated from the unary phase parameter m alone, independently of a
   supplied refutation. B proves its generator terminates in polynomial time
   and outputs at most (m+2)^d nodes/bits, with the claimed canonical structure.
2. The exact local transition relation is computable in polynomial phase time,
   with read-only D_m and a positive theorem-membership set H.
3. The local cap is w=C ceil(log2(m+2)). Marks and their IDs are included.
4. Each accepted module is replayable into the original Horn proof rules,
   with imports referring to earlier actual theorem roots.

Then the deterministic capped BFS and bank saturation terminate in time
polynomial in m. They find a terminal module whenever there exists an ordered
sequence of capped modules over D_m whose theorem imports are earlier exports
and whose last module proves False.

Proof. The base wire together with one marker and optional gamma ID for each
object is a lossless code for the entire local state. At most 2^(w+1) local
states have cost at most w. Since w is a fixed constant times log m, this is
polynomial in m.

The current action generator has only fixed-arity products over local object
and fact slots, plus K dictionary imports and local mark/hyp choices.
There are at most O(w) local slots. The Horn rule set and pattern depths are
fixed. Therefore branching, matching and each transition take polynomial
phase time. Full BFS, including linear visited-state lookups if necessary,
has a fixed polynomial bound.

A round exports only IDs outside H. Every nonterminal productive round adds
at least one of K IDs. Hence there are at most K productive rounds and one
final round. Existing valid paths remain valid when H grows, since hyp tests
positive membership and no rule tests absence from H.

At the fixed point, every capped module whose imports belong to H has every
reachable state visited by the full BFS. Induction over any proposed ordered
module sequence puts its exports in H. Its final terminal path is therefore
found. This proof does not require an efficient algorithm mapping an input
refutation to its witnessing module sequence.

A saved BFS predecessor path has at most 2^(w+1) steps. At most K theorem
exports are saved, with one terminal receipt. Replay adds their original
Horn rows once in module order and uses prior roots for hyp. Its total size
is polynomial in m. Shared prefixes may be replayed separately for different
exports; K times a polynomial remains polynomial.

All these bounds have fixed exponents. B can express the finite arrays,
prefix invariants, positive-bank monotonicity and bounded BFS by the same
polynomial-bit table machinery used elsewhere in this campaign. The theorem
still requires an exact B-valid dictionary generator and replay binding.
The local Python tests alone are not that unbounded theorem.

## The extra lemma required for a blank machine

The missing coverage assertion has the following form, for fixed a and C:

  B proves: if Ref_G(Q,p), then for some m <= (|p|+2)^a,
  there exists an ordered sequence of C log(m+2)-bit modules over D_m,
  depending only on prior bank exports, that ends in False.

Together with the conditional saturation theorem this gives polynomial
conditional accepting time in |p|. Running all phases through m adds only
another fixed polynomial factor. A fixed deterministic implementation and
its literal binary-TM simulation must still be supplied and counted.

The displayed coverage assertion is existential in its module sequence.
No polynomial-time p-to-module extractor is logically required. Nevertheless,
its dictionary generator is one fixed algorithm of m alone. It cannot receive
p as hidden advice. Neither the supplied-proof compiler nor a short proof-DAG
description establishes this assertion by itself.

Soundness of bank replay gives an actual Horn derivation. Turning a shared
object DAG into an ordinary Q refutation needs the separately established
B-feasible DAG-to-Q proof simulation. Naively unfolding the formulas can be
exponential and is not being substituted for that source result.

## An all-named decomposition lemma

Suppose D is downward closed and contains every ground object occurring in a
given ground proof of the fixed Horn theory. Full finite-domain Horn closure
over D reproduces that proof, by induction over its rows.

This is polynomial in |D|. If the maximum predicate arity is r, there are
O(|D|^r) possible ground atoms. If the maximum number of variables in a rule
is v, at most O(|D|^v) assignments are checked per rule sweep. Both r and v
are fixed constants. Closure adds a new atom or stops, so a direct saturation
implementation has a fixed polynomial bound. It stores earlier row references
rather than copying their derivations.

For a theorem-only bank, the same conclusion can be implemented by seeding it
with the archived finite-domain closure's theorem rows and auxiliary facts.
All-named logical axiom instances, including the complete UI substitution
checks, are then already paid. Subsequent named MP needs at most three named
objects and two imported theorem roots. Named GEN needs at most the source
and target objects. Each such module has O(log(|D|+2)) wire cost.

For UI, a mere syntactic root pattern is not enough. The actual SF/ST/NT/NF
side conditions must be paid. The archived dictionary-closure/axiom-corpus
lemma is the appropriate source. It must include all normalized proof rows,
including the swapped bound/free namespace UI rows inserted in GEN repair.
This note does not assume that every UI has the simple original namespace
orientation.

The current phases function starts with an empty H. The optional one-time
Closure(D).run() seed is a distinct implementation extension under development.
It is mathematically sound when the shared original Horn rows from that
closure are retained and used as the actual initial bank proofs.

This all-named lemma resolves decomposition given a suitable dictionary.
It does not provide the required p-independent dictionary. Anonymous objects
outside D are exactly where the stronger local-module method may help:
a module can use unnamed intermediate formulas and export a named theorem.
Their weighted local-width bound remains a separate obligation.

## Why a supplied-proof dictionary is insufficient

For a supplied explicit proof DAG, collect all of its objects and subobjects.
That gives a dictionary depending on the supplied proof. Once its size is
polynomially bounded, the all-named lemma gives a polynomial verification or
relative-decomposition result.

The blank-search requirement has a different order of quantifiers:

  supplied-proof result:
    for every p, there exists a small D_p covering that proof;

  required search result:
    there is one fixed generator m -> D_m such that every refutation p
    has some covered, possibly different, refutation at polynomial m.

The first does not imply the second. In particular, taking the union of every
D_p for all p of length n can be exponential.

A concrete counting example uses ordinary theorems, so it does not assume
that Q is inconsistent. For each length-l binary string s, form a distinct
O(l)-bit formula A_s using a fixed alphabet of connectives and two fixed atoms.
The identity A_s->A_s has a constant-row Hilbert derivation of O(l) printed
bits. There are 2^l distinct such roots. An exact structural dictionary that
contains all of those roots needs at least 2^l entries. No fixed polynomial
dictionary can literally cover every short input proof in this way.

This rules out universal input-preserving dictionary coverage. It does not
rule out the displayed existential refutation-coverage lemma. A coverage
argument may remove irrelevant formulas, choose a different refutation, or
derive named conclusions through anonymous local work. The counting example
does not prohibit any of those possibilities.

## What a successful remaining argument must supply

A sufficient positive result can combine:
- a fixed unary-generated polynomial dictionary family;
- a B proof that every ordinary refutation admits some alternative module
  decomposition over a polynomial phase of that family;
- a logarithmic bound on the complete live wire, including global addresses;
- the existing exact saturation and original-rule replay.

It can instead enlarge the global bank to a fixed-arity collection of named
auxiliary facts. That repairs some local-width issues at polynomial cost,
but still needs dictionary coverage. A symbolic dictionary with holes or
parameters would be a different interface and would need its own identity,
matching, state-size and soundness proof.

At present the addressable bank has a sound conditional reuse mechanism and
concrete positive families. The unresolved point is the uniform B coverage
lemma. Neither the address-cost obstruction nor the dictionary counting
example is a general impossibility theorem for the requested Q machine.
