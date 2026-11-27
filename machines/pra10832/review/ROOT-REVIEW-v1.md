# Root source review of the direct PRA and Z constructions

27 November 2026. This is an independent source review by the coordinating agent.
SOURCE-PINS-v1.json records the versions read. This is not a completed
Protocol_A release or an independent proof of the final ROM machines' entire
calibration. The authors are assembling their final manuscripts.

## PRA proof language and certificate clauses

The direct presentation is classical first-order PRA with symbols for every
finite primitive-recursive function description, their defining equations,
successor axioms and quantifier-free induction with arbitrary parameters.
It permits arbitrary quantified intermediate formulas, MP and GEN. It does
not substitute a parameter-free or purely equational fragment.

I read every rule in rules.py and checked the following points.

1. Function descriptions have checked arities. Nullary zero, nullary
composition and recursion at parameter arity zero are admitted. Projection
has an explicit strict bound. A term application consumes a certified
argument list of the same arity.
2. Formula recognition includes arbitrary universal quantification.
Quantifier-free recognition has no universal constructor. The induction
body is certified by that latter predicate.
3. Plug removes the distinguished variable slot and lowers old parameters.
Keep changes its distinguished variable while retaining the other indices.
Under fixes a new bound zero and shifts the image of each outer variable.
Consequently the induction base uses Plug(zero), its step uses Keep(S(v0)),
and its two universal quantifiers lower parameters in the same way as the
base. These are different operations for a necessary reason.
4. Equality replacement uses an arbitrary formula with a distinguished slot,
including formulas with nested binders. Its two capture-free substitutions
are certified, rather than replacing equality by a term-only congruence rule.
5. Sorting conclusions, and the guarded graph behavior of the auxiliary
relations, support induction over any finite ground certificate. Some
auxiliary rules accept untyped raw arguments. Their soundness claim is
restricted to the typed arguments delivered to a D axiom, which is the
claim actually needed. MP and GEN preserve well-formed conclusions from
earlier D derivations.
6. Named-variable translation must allow a shared line to be requested in
different free contexts. The manuscript gives an explicit proof-tree
translation with fresh extensions at MP and the generalized variable in
slot zero at GEN. Duplication is permitted and bounded by primitive
recursion. This does not assume that one fixed free-variable order works
through the entire shared input proof.

The manuscript's internal argument uses quantifier-free induction on
primitive-recursive checker predicates and bounded products of local
tests. It never evaluates a variable-indexed primitive-recursive function
description. This is the appropriate distinction for a uniform PRA
proof-transformation argument.

## PRA's first direct stack compiler

I read stack_program.py and build.py. The prefix parser starts with pending
slots minus one equal to zero. A pair bit increments that count; a leaf bit
decrements it or finishes the root. Its reversal stack restores prefix
order. Emission constructs the right subtree before the left and the pair
bit, so the final top of stack is the root.

Clause premises are checked in their declared order. The construction of a
successful script emits premise certificates in reverse order to put the
first premise on top. Complete tree codes are prefix-free, so comparing a
head consumes exactly one judgment and cannot splice two judgments.
Copies restore the source through the scratch stack. The scratch, pending,
and expected stacks are empty at successful command boundaries.

Retry clears the twelve non-counter stacks. The first compiler's counter
enumerates positive binary integers, and appending a high sentinel bit
embeds every finite successful command word.

For the 27-column physical implementation, I checked all walk offsets.
A push reaches the first absent cell, fills presence and datum, and returns
through marker columns. A nonempty pop finds the first absent cell,
backs up one full row, clears the former top, and returns through the
same markers. Empty pop returns from the initial presence cell. The halt
successor scans to the true origin before entering halt. These arguments
apply to every finite canonical vector of stacks, not only tested vectors.

A useful stronger invariant than the manuscript needs is that only raw
commands add bits to the parameter stack T. Within an L-bit trial, all
parameters consumed from T together have at most L bits. The manuscript's
larger explicit primitive-recursive bound is safe; this observation is not
being substituted for a checked numerical runtime formula.

These paragraphs review the original direct implementation. The later
ROM table has a different, top-down certificate search, so its own
calibration must be stated and checked separately.

## Z proof language and typed code

I read all eight nonlogical axiom families in rules.mjs. They are
Extensionality, Empty Set, Pairing, Union, Power Set, Infinity, Foundation
and full Separation. There is no Choice or Replacement. Infinity has an
empty member and closure under the von Neumann successor operation.
Foundation says every nonempty set has a member disjoint from it.

Separation has arbitrary formula a, distinct variables x,y,z, and y not
free in a. Its conclusion is the usual subset of z selected by a.
Parameters and arbitrary quantifiers in a are retained. The substitution
rules implement literal variable substitution with its capture condition.
The identity and inactive branches account for substitutions that need
not traverse a binder.

The compact representation reuses tags between different syntactic
sorts. The required property is injectivity for each typed constructor
family and distinct outer tags for the seven judgment relations.
Disjoint names and formulas as raw binary trees are not required.
The author must prove the typed decoding invariant before using this
compression in the final ordinary-proof correspondence. An untyped
uniqueness assertion would be too strong and is not used here.

## Shared ROM interpreter and binary compiler

I read the Z stored.mjs and table.mjs source. A selected rule parses one
finite prefix tree for each parameter, constructs and compares its
instantiated head with the first pending goal, and prepends its premises.
The ROM opcode cases distinguish literals, variable copies, parameter
parsing, comparison, goal insertion and rule end. Skipping a rule consumes
all three bits of each parameter index and stops at the correct end marker.

The expected and scratch stacks return empty after comparison/copy.
The pending-child counter is empty after each complete parameter parse.
The persistent ROM is excluded from retry clearing. Its counter enumerates
all finite binary words, starting with the empty word, rather than the
positive-integer convention of the original PRA stack compiler. This
difference was reported to both authors for their final manuscript.

In the four-symbol stack representation, push shifts the suffix right
through a carry; pop shifts it left and erases the last duplicated cell.
Return scans to the left blank and then moves to the first delimiter.
Both operations preserve the order and contents of every other stack.

The binary compiler uses two cells per four-symbol cell. Its fast
right-moving branch is valid only when the high written bit equals the
already-read high bit. Every other branch writes the low bit, returns to
write the high bit, and aligns at the adjacent pair. I checked both move
directions, the special halt target, and the untouched-cell writes.

The finite quotient keeps write and direction unchanged and respects
both successor classes with a separate halt class. That is enough for
step-for-step simulation under the resulting map. Its implementation
does not need to compute a maximally coarse bisimulation to be sound.

## Separate checks of the delivered tables

check_literal_tables.py independently parses the serialized tables, with
no imports from either generator. It checked two rows per dense working
state, binary writes, L/R moves, one designated halt state, every target
in range, and graph reachability of every working state from zero.
It rejects missing rows, duplicate rows, nonbinary writes, stay moves
and out-of-range targets.

The exact results are in literal-table-review.json.

- Z: 9,677 working states, 19,354 rows, one halt transition.
- PRA ROM: 10,832 working states, 21,664 rows, one halt transition.

These checks establish the table format and counts. They do not prove
the theorem identifying nonhalting with ordinary consistency.
The finite compiler certificates and the unbounded interpretation
arguments have separate roles.

## Remaining review

The final self-contained manuscripts must bind these source arguments
to the exact ROM images, loader tables and quotient maps, and explicitly
compose their ordinary-proof maps with all physical steps in the flat
history representation. The authors are preparing these arguments and
Protocol_A inventories. This review does not close that remaining work
or call either large baseline a competitive champion.
