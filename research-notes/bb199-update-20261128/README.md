# Can SEFA prove that EFA or B fails to determine BB(199)?

**Subsequent result.** The [191-state independence paper](../bb191-independence-20261128/README.md) supplies the two one-way reductions needed to prove numerical non-determination by EFA and B in SEFA. The earlier checkpoint below records the evidence available before that proof. An equivalence with ordinary Con(Q) in EFA remains open.

The unconditional answer remains open in this checkpoint. Here SEFA means EFA plus total superexponentiation, and B means IΔ₀ + Ω₁. To determine BB(199) means to prove an exact numeral value for the maximum blank-tape running time of a halting 199-state binary machine. All reductions in this note use ordinary proofs with cuts and explicit first-halting histories.

**Conditional paper result.** SEFA + Con(PA) proves that neither EFA nor B determines BB(199). The argument pads PA184 with 15 unreachable states. A purported numerical upper bound, together with the simulation up to that bound, would yield a PA refutation in either case. [Proof and assumptions](conditional-bound.md)

## The 191-state candidate

The new candidate changes the set-existence clause in PA184. At distinct labels, let A be the old set, y the distinguished point, and φ a formula with parameters. The clause asks for Z with

    A ∩ φ ⊆ Z ⊆ A ∪ φ,       and       φ(y) implies y ∈ Z.

The original upper bound required every member of Z to satisfy φ. Weakening it makes a small witness possible even when φ is unbounded. In the usual binary-digit model of hereditarily finite sets, choose A with y adjoined if φ(y) holds and choose A otherwise. EFA constructs either set using exponentiation. When the old-set and point labels coincide, the old-membership test under the element quantifier becomes the diagonal bit test. That bit is always zero. The corresponding choices are the singleton of y and the empty set.

In the opposite direction, specialize φ(t) to membership in A or equality to y. Away from y the lower and upper bounds then agree. At y the point clause requires inclusion. This recovers ordinary adjunction at the level of the displayed schema. For the native language, equality here must be realized by a relation that respects membership in both argument positions. The raw equality opcode alone does not supply that identification. The quantified proof translation also has to handle coincident labels and justify fresh output labels.

**What remains.** One route would certify, for this exact table, a uniform translation from any ordinary Q refutation to a flat halting history whose existence EFA proves. In the other direction it would extract an ordinary EFA refutation from a supplied first-halt history in SEFA. A proof of numerical independence in SEFA also needs the relevant unprovability argument *inside SEFA*. Invoking the external theorem that EFA cannot prove Con(Q) establishes a different metatheoretic statement. This release records the construction and physical checks; the unconditional BB(199) conclusion and an equivalence with ordinary Con(Q) remain open. [191-, 193- and 196-state implementations](../pointed-adjunction-20261128/README.md)

## Earlier experiments

The [one-column classification](column-axioms.md) concerns 81 total Boolean rules with ordinary equality and irreflexive membership. The classification identifies four consistent presentations interpreting Q in that family. Its finite-model portion has an executable check. The [Q calculus checkpoint](../q-calculus-update-20261128/README.md) records the separate complemented-adjunction approach.

The older [223-state CADJ table](cadj223.tm) and its [7,128-window receipt](cadj223.json) document the intermediate result. Two further comparison tables accompany this note. The 230-state table for mask 233 passed 7,636 execution windows. A 209-state implementation of the pointed schema passed 7,060. Each reproduced its blank startup at 44,269 steps. The filename `gate233.tm` refers to the Boolean mask, not the state count. Run `python -B replay.py` from this directory to regenerate both tables using their saved compiler choices. Run `python -B scan199.py` to regenerate the finite-model enumeration. [230-state receipt](gate233.json) · [209-state receipt](pointed-interpolation.json)
