# Ground proof search with every typing and conversion rule charged

The source and physical tables in this directory are oversized reference implementations. The existing 196-state PA machine remains the retained result. The 33 Horn schemas and their exact compact register source are in horn-source.json. The register-code hash is c1c6807c6f508e84a6035cef9849b047ce7a0f9d329d5dd40bfe65a86cafab9a. The physical table uses 66,999 graph-reachable working states. This comparison prices one direct backend and gives no lower bound on the descent calculus.

## Encoding

Write C(x,y) for the published Cantor pair. Object application is J(x,y)=2C(x,y)+1; object constants have distinct even codes. The encoded object false is zero. The type arrow is a fixed object-level syntax constructor built by curried application of its own even constant. Read a type code as an arrow when that pattern matches, as o for the designated o constant, and as n otherwise. The recursion on arrow components strictly decreases the enclosing raw code. Thus even a junk type parameter has a well-founded simple-type reading. Every genuine type has its canonical code. No equality-conversion rule for type codes is present.

Machine-level implication is exactly the original I(x,y)=4C(x,y). A Horn atom with fact tag j and payload u is 4C(j,u)+1. Binary and ternary payloads use right-nested J. The tags for Proved, Typed, Axiom, Equivalent, Expects and Applied are distinct. Tags and object constant codes may overlap because they occupy different positions. Proved(false) has code one. Machine code zero denotes truth, including the exceptional I(0,0)=0 case. The machine-level old generalization always yields a residue-two atom, outside these six tags. This convention allows the old MP and stack helper routines to survive.

## Typing and raw conversion

T(K,A→(B→A)) and the standard three-parameter T(S,...) schema introduce typings for the two combinators. There are eight fixed declarations of object symbols. The usual application rule has four independent metavariables. The following three Horn clauses express its exact instances with three parameters apiece.

    T(f,A→B)             ⇒ Expects(J(f,A),B)
    T(x,A)               ⇒ Applied(J(f,A),J(f,x))
    Expects(k,B), Applied(k,y) ⇒ T(y,B)

Injectivity of J identifies the same f and A in both premises of the third rule. Conversely the ordinary application rule follows in three steps. Reading a Horn type code by the total function above therefore gives an actual simple typing for every inferred object. An induction on finite simple typing derivations gives Horn typings using canonical type codes.

Five rules generate E, the raw SK conversion relation. The two contractions are ground K and S equations. Two rules give application congruence separately in each argument. The fifth is E(a,b),E(a,c)⇒E(c,b). Every raw code u has an equation E(Kuv,u), so taking this equation twice gives E(u,u). The Euclidean law with this reflexivity gives symmetry, and symmetry with the same law gives transitivity. Thus E is exactly ordinary raw SK convertibility on ground expressions, treating even constants and any unknown opaque leaves as atoms. Every finite E proof gives a finite conversion zigzag.

Raw intermediate terms can be ill typed. If both endpoints have type o, SK confluence joins them by two *forward* contraction chains. This is the ordinary orthogonal K/S system: parallel contraction commutes with capture-free replacement of each first-order pattern variable, and its complete-development triangle gives finite confluence by induction. Reduction preserves the endpoints' simple typings. Reversing the second chain therefore produces a derivation in the exact descent checker whose intermediate lines each have type o. This argument is formalizable in PA using finite parallel contraction certificates and induction on the finite input zigzag. It does not assert that arbitrary untyped codes normalize.

## Object proof rows

Twelve rows emit Axiom(p) for the twelve frozen descent schemas. There are three generic object rules:

    Axiom(p), T(p,o)              ⇒ Proved(p)
    Proved(p), Proved(imp p q)    ⇒ Proved(q)
    Proved(p), E(p,q), T(q,o)     ⇒ Proved(q)

Axiom instances range over raw codes. The full formula typing guard ensures their actual parameters occupy the intended types in each row. In particular the predicate in each descent schema has type n→o. None of the twelve axiom schemata can replace a fixed symbol. Horn derivations of ground Proved facts translate into ordinary descent derivations using conversion joining as above. Conversely each of the descent checker's three commands translates using the corresponding Horn template, conversion congruence and syntax-directed typing. The earlier paper comparison then applies to ordinary PA with arbitrary parameters.

## Legacy register scheduler

The original PA source intervals [503,2258) and [2258,3658) are replaced respectively with all 33 Horn schemas and the push-zero macro. This preserves the old saved-top, opaque generalization and rho8 push, offset additions, MP, Shift, register reset and enumeration routines. The old guarded top now selects zero in both branches. The 33 emitted formulas occupy the 33 former head positions in the generalized stack contract. Each is greater than one: direct facts are Typed, Equivalent or Axiom tags distinct from Proved; a conditional rule has strictly positive antecedent and is divisible by four. Initial Shift therefore never mistakes these fixed emissions for the goal.

The old 8-, 9- and 10-shift helper sequences use 35, 36 and 37 shifts respectively. This accounts for the 27 additional head slots. The rho8/opaque-generalization residue mismatch remains exact. Prefix the old argument-fetch words with push to save an arbitrary incoming top and clear its caches. For a head selector, use AX with the chosen three parameters in the zero-cache state and advance the appropriate number of shifts; remove the residual stack items with the same generalized pop/discard words. For a machine-level MP inference use the original compiler with the longer helpers. Thus any finite ordinary Horn inference tree can be embedded as an enumerable word. Unexpected early Shift halts already supply a refutation. This register-word adaptation is a paper argument; the complete variable-length head-selector proof has not undergone independent replay.

For the other direction, interpret ground fact atoms by existence of a finite Horn proof and residue-two atoms as true. For other atomic codes use false. Evaluate material implications recursively over the decoded formula, treating zero as true. Inside PA, finite Boolean valuations on all needed atom occurrences exist by induction using excluded middle for the particular arithmetic Horn-provability predicate. This does not ask PA to evaluate arbitrary arithmetic truth. All 33 ground schema instances evaluate true under this valuation, by concatenation of supplied finite Horn proofs. Every emitted rho8 evaluates true as a propositional tautology, and all opaque generalizations are true. Successful MP preserves truth. A halt with top+cache equal to one produces the true atom Proved(false), hence a finite Horn proof and an ordinary PA refutation.

The original before/after control destinations agree at all 657 surviving sites outside the two replaced intervals. Internally, only closed stack macros are concatenated, so each reaches the following macro with its advertised stack effect. The term application macro uses two increments in the old scaling site instead of four and pushes the odd tag; the fact constructor uses the original four-times pair followed by one increment. Positive correctness of this macro arithmetic and the original proof-word enumeration are inherited contracts. The maximum source path length of 113 exceeds the public boot framing convention.

## Independent reference backend design

The compiler stores a fixed 14-bit source address, followed by tokens B, nine unary registers separated by SEP, and END. Their two-bit codes are B=10, UNIT=11, SEP=01, END=00. The blank initializer writes source address 25 and logical registers (2,0,...,0), the public clean file after the physical-register permutation. It reaches its first dispatcher after 76 binary transitions. The two-way infinite tape remains blank beyond the finite encoding.

The ROM reads the address and chooses the source action. Increment locates the indicated run and inserts one UNIT, carrying each displaced token rightward until END. Decrement detects an empty run or copies subsequent tokens one place left, stopping once it copies END. Both routines restore the head to B. The result flag and current address select the correct successor. The writer overwrites the address and returns to its first bit. Every scan terminates on the finite encoding. Induction on each token run proves the intended operation for arbitrary register values. The bit compiler explicitly reads both token bits, writes both bits, and moves to the correct aligned neighboring pair. A source halt enters the sole external target. Every continuing instruction takes positive time. The standard positive-block induction on a supplied finite trace, and the direct expansion of each finite source run, give the conventional two-way simulation in PA. No register operation relies on an unbounded interpreter oracle.

The literal table is horn-reference.tm.gz (dense text after decompression, SHA256 693ea0a621b9c5bfb2c753cbe7206316ed37d46de00caddfbd6f7cca322a27e4). The bounded audit reopened the compressed table and verified all 17,652 opcode/branch fixtures and their complete output tapes, together with blank startup. Its longest fixture took 402 transitions. These fixtures support the stated invariant without proving it for arbitrary register lengths. No independent end-to-end qualification of this oversized route or kernel proof is claimed.
