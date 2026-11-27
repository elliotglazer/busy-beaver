# A complete binder-free PA calculus, with its costs exposed

This packet supplies an exact proof format and a conventional internal-comparison argument. It does not supply a smaller literal machine. The complete fourteen-row axiom emitter already has 5,858 register instructions and 238 source DAG nodes, before its type checker, proof driver, conversion checker and binary runtime. These are source metrics, not physical states. The straightforward typed SK route therefore does not currently improve on PA196.

## Syntax and the complete basis

There are two base types, n for natural numbers and o for propositions, with simple arrow types. All proof-search expressions are closed SK application trees. K and S have their usual simple-type schemes. The remaining constants have these fixed types:

- zero : n; succ : n -> n; add,mul : n -> n -> n.
- eq : n -> n -> o; false : o; imp : o -> o -> o.
- all : (n -> o) -> o; mu : (n -> o) -> n.

Only natural numbers are quantified. There is no quantifier over predicates or functions, no recursor, no unrestricted function-extensionality row and no NF fixed-point tester. A proposition is a closed term of type o. Ill-typed instances must be rejected.

Write P -> Q for imp P Q, not P for P -> false, and A(P) for all P. Each line below is an axiom family over ground substitutions which make the whole line well typed.

1. P -> (Q -> P).
2. (P -> (Q -> R)) -> ((P -> Q) -> (P -> R)).
3. (not P -> not Q) -> (Q -> P).
4. eq x x.
5. eq x y -> (P x -> P y).
6. A(P) -> P x.
7. P(mu P) -> A(P).
8. not (eq (succ x) zero).
9. eq (succ x) (succ y) -> eq x y.
10. eq (add x zero) x.
11. eq (add x (succ y)) (succ (add x y)).
12. eq (mul x zero) zero.
13. eq (mul x (succ y)) (add (mul x y) x).
14. P zero -> (A([x](P x -> P(succ x))) -> A(P)).

Here [x] is a metalevel SK bracket-abstraction algorithm, not an extra proof-search binder. The exact generated SK tree for line 14 appears in sk-pa-calculus.json. For any ordinary arithmetic formula, its free parameters can be abstracted or supplied as ground arguments. Its predicate may contain arbitrary nested natural-number quantifiers. Thus line 14 is full PA induction, including parameters, and not quantifier-free induction.

The proof format has exactly three command forms: insert a typed ground instance of one of these fourteen rows; modus ponens between two previous lines; or one typed contextual K/S reduction or expansion in a previous line. Conversion checks one explicit binary path and one of K x y -> x or S f g x -> f x (g x). It does not call a normalization or theorem-proving oracle. Proof search can enumerate finite coded command lists and accept a checked list whose last line is the literal constant false.

The conversion command is essential. Merely listing contextual implication axioms and then assuming all contexts have already been normalized would hide the same work. This packet keeps it explicit and prices neither it nor the type checker as free.

## Ordinary PA refutations translate into this calculus

Translate an ordinary arithmetic term to its curried constant application. Translate formula connectives to imp and false, and translate universal quantification as all applied to SK bracket abstraction. Treat existential quantification as the usual negated universal. Standard bracket abstraction reduces [x]t applied to u to t[u/x] by finitely many contextual SK steps.

The classical propositional axioms and modus ponens translate directly. Universal instantiation uses row 6 followed by these explicit SK conversions. Equality substitution is row 5, with the formula context bracket-abstracted; reflexivity is row 4. The six noninduction arithmetic axioms translate directly, and each induction instance is row 14, again followed by bracket-abstraction conversions.

The generalization rule has a finite syntactic translation. Suppose a preceding ordinary derivation proves phi(x), with no undischarged hypotheses. Let P be its translated predicate abstraction, with the remaining parameters supplied. Recursively translate the preceding derivation with x assigned the closed term mu P. This gives P(mu P). Row 7 and modus ponens give A(P). This construction does not require establishing that phi is true or deciding whether it has a counterexample. For a parameterized proof, the construction is uniform in any supplied ground assignments to its other free variables. Recursion is on the ordinary derivation tree.

The usual Hilbert quantified-distribution theorem can also be generated with these rules. Instantiate A(P -> Q) and A(P) at mu Q, use propositional modus ponens to get Q(mu Q), and use row 7. Conversion supplies the pointwise implication abstraction. Thus generalization and quantifier distribution have not silently disappeared.

## Reverse translation and internality in PA

For each supplied finite typed derivation, expand K and S into typed lambda terms and normalize its finitely many terms. The nonlogical constants are inert during this normalization. After eta-expanding the arguments of all and mu to functions n -> o, each ground term of type o has a first-order arithmetic reading. All surviving bound variables are natural-number variables. Higher-order auxiliary combinators have no higher-order quantifier to normalize into.

For an arithmetic predicate Phi(x,z), interpret mu Phi as the least x with not Phi(x,z), if there is one, and as zero otherwise. PA proves existence and uniqueness of this value, using the least-number principle for the particular formula Phi. A finite derivation contains only finitely many nested mu definitions. Process those definitions from the inside outward, using conservative definitional extensions and then their standard elimination. If two occurrences use syntactically different but provably equivalent predicates, the least-counterexample definition proves equality of their chosen values. No extensionality or choice principle over arbitrary sets of naturals is needed.

Row 7 is then a PA theorem: if a counterexample exists, the selected least one cannot satisfy Phi; if none exists, every number satisfies Phi. Rows 6 and 14 become ordinary universal instantiation and full PA induction. The arithmetic and equality rows are ordinary PA theorems. Modus ponens is preserved, and every one-step SK conversion preserves the normalized reading.

The normalization argument must itself be available in PA. One must not use a set-theoretic reducibility interpretation as an unexplained internal argument. Quantitative normalization bounds for simple types give a primitive-recursive normalization procedure. The original quantitative bound is in Schwichtenberg's paper, and an arithmetic normalization argument is also given by David and Nour for a stronger extension of simple types:

- Schwichtenberg, Complexity of Normalization in the Pure Typed Lambda-Calculus, https://www.sciencedirect.com/science/article/pii/S0049237X09701430 .
- David and Nour, An arithmetical proof of the strong normalization for the lambda-calculus with recursive equations on types, https://arxiv.org/abs/0905.1032 .

Apply the finite proof translations to a supplied proof code; do not assert uniform truth of arbitrary PA formulas. Typed normalization, finite template construction, bracket abstraction, proof substitution and definitional elimination are effective syntactic transformations whose required totality can be proved in PA. The intended conventional claim is PA |- Ref_SK(p) implies existence of an ordinary PA refutation, and conversely for an ordinary PA refutation. This remains a submitted proof outline, not an accepted internal theorem or a new kernel-checked theorem.

Root review identified a remaining coherence obligation in the implemented format. The checker infers types afresh for every proposition and compares erased SK syntax during modus ponens. Identical ground SK subterms can receive different internal type assignments in different lines. A completed translation must either prove that those assignments have the same first-order reading, or explicitly annotate every occurrence and make modus ponens and conversion check the relevant annotations. The simpler implementation fix is explicit type annotations, with its own additional cost. Until that fix or the erasure-coherence lemma is supplied, the implemented checker does not establish the proposed internal equivalence.

## Implemented and measured

sk_pa_calculus.py implements the complete ground syntax, simple-type inference with occurs checking, the fourteen exact schema trees, and the three finite proof-command checks. It checks an eight-line derivation of all(K(false -> false)). That example uses classical identity, a reverse K conversion, and the counterexample generalization row. Negative checks reject an ill-typed quantifier row and a nonpropositional term.

price_sk_basis.py prices all fourteen row emitters using the pinned PA196 register macros, replacing the four-times-Cantor constructor by twice-Cantor application. Constants use odd codes, applications even codes. All row emitters have closed control boundaries. The complete forest has 5,858 instructions, 238 DAG nodes, depth 28 and maximum zero run 9. Its source SHA256 is ff289d5667e2419d5bed2f8658acde419659b8f096eb658a59dca80e7470d0e4.

This forest is not yet an admissible source for the old physical allocator: its nine-zero path exceeds the old six-zero restriction. More importantly, type inference, proof enumeration, typed contextual conversion, term-coded modus ponens, startup and literal simulation remain uncompiled. No 191-state or other physical state-count claim follows.

This makes the previous proposal's logical support explicit at the algorithmic-calculus level, while leaving the type-coherence issue for proof-translation review. The measured size gives a reason to prefer a more economical specialized calculus or a better physical compiler over a direct transplant of general typed SK syntax.
