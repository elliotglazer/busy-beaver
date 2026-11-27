# Independent mathematical review of PRA243

Reviewer: `/root/efa_champion`. Date: 27 November 2026.

## Conclusion and scope

I found no blocking mathematical error in the assigned ordinary-PRA calibration of the pinned PRA243 manuscript. At the level of a written mathematical proof, its constructions give primitive-recursive transformations between ordinary PRA refutations and numerical H11 refutations. The treatment of unrestricted first-order proof lines, Booleanization of equality, quantifier-free induction, empty parameter tuples, and nullary composition is adequate at that level.

This conclusion concerns the mathematical part of the stated theorem. This review does not independently repeat the register compiler, 243-state table reconstruction, or literal tape-history checks. Those are separate dependencies of the full machine theorem. No Lean verification or complete executable ordinary-Hilbert-proof translator is supplied here. The independently replayed finite certificates below supplement the paper argument; they are not an implementation of its uniform cut-elimination procedure.

The exact reviewed source is:

`pra-champion-20261127/research/pra243/protocol-a-candidate/pra243.tex`

SHA256 `df8bdb201f090816920e10f9d0bb788d955cb17cd25d778bd057039b03efe843`.

The frozen seed input is:

`pra-champion-20261127/research/pra243/equation-seeds.json`

SHA256 `9c7f06eb86e730725ea37c35160929078c1a1e18b6a5a01dc6159f850c84a198`.

I read the ordinary syntax, cut reduction, logical adapters, equation compiler, induction witness, and H11 calibration in the exact TeX. I also read the corresponding source notes `ORDINARY-TO-EQUATIONS.md`, `EQUATIONS-H11-ORDINARY.md`, `HERBRAND-ADAPTERS.md`, and `../HERBRAND-PRA.md`. The TeX includes the relevant substance of those notes. I inspected the author's seed checker to understand the data format, then wrote a separate checker without importing it or its generator. I did not use the author's `ADVERSARIAL.md` as a premise for this conclusion.

## Uniform cut reduction inside PRA

The important separation is valid. A source proof may have arbitrary quantified intermediate formulas. It is first converted to a pure first-order derivation from a finite collection of universal axioms with quantifier-free matrices. Only the ground matrix instances extracted after cut elimination are Booleanized. Consequently the argument does not assume a truth evaluator for arbitrary first-order formulas, and it does not use a universal evaluator for arbitrary primitive-recursive function descriptions.

The manuscript's one-sided calculus permits a principal formula to remain in its side context. This is a convenient presentation of contraction, and it is the main point that needs attention in its mix argument. I checked the following cases.

1. Inverting a conjunction replaces it by the chosen conjunct. If the principal remains in the selected premise, the inversion is applied recursively to that premise before it is returned. Merely selecting the premise without removing the retained principal would be insufficient; the paper includes the required recursive step.
2. Inverting a universal first freshens the eigenvariable against the desired term and the side context. After recursively removing a retained universal, substitution of the desired term gives its required instance. The target term is not captured by the freshened variable.
3. Inversion through a lower cut preserves that cut. Where an occurrence being inverted also supplies a cut principal, weakening restores the designated cut principal before rebuilding the cut. The side context carries the desired inverse formula. Thus this case does not need a distinctness assumption on occurrence labels.
4. For a mix on a composite formula, one may swap the two premises once so that the left cut formula is a disjunction or an existential. The recursive mix then descends only through the left proof, keeping the right proof fixed. At a matching disjunction the possibly retained copy of the cut formula is removed by a recursive call on the proper left premise. The two inverse right proofs support cuts on the two smaller disjuncts. An existential uses the actual displayed left witness in the inverse right universal.
5. For a literal mix, an essential complementary leaf is replaced by a weakening of the right proof. All other inferences commute with the mix. Eigenvariables are freshened against the entire added right context. A cut on a truth/falsity constant is handled by erasing the false disjunct and weakening. This is separate from the ordinary complementary-literal case.
6. Repeated formulas do not invalidate the construction. A designated side context may retain a required formula, and weakening can restore a formula needed for a rebuilt inference. The final sequent is contracted to a set. No rule uses the number of occurrences as arithmetic evidence.

The uniform primitive-recursive claim is justified by the dependence of these constructors, rather than by an appeal to ordinal termination. There is a fixed inversion/substitution routine; a fixed mix routine using those routines; a fixed one-rank pass using mix; and finally an ordinary numerical iteration of the one-rank pass. The rank parameter selects which cuts are transformed. It does not define a new function by evaluating a variable function description.

Here is a more explicit way to see the recursion bound that is implicit in the paper. Compile an inversion or mix call into a finite stack of requests to proper subtrees of its original left proof. Renaming preserves the tree shape. There are at most the nodes of the original tree in this request tree, or at most `2^(h+1)` if only the height `h` is retained as a coarse bound. Each returned record uses already-defined primitive-recursive renaming, substitution, finite concatenation, and, for mix, inversion routines. Take a monotone primitive-recursive majorant of the sizes of these fixed lower-level operations and iterate it for that bounded number of records. This bounds both the request data and the accumulated output. It avoids an inference that arbitrary recursive parameter substitution is automatically primitive recursive.

A one-rank pass walks the *original* input proof tree in postorder. Its transformed premises are values passed to the already-defined mix function. Their large sizes do not add recursive calls to the original traversal. Another iteration of a fixed primitive-recursive majorant over the original node count therefore bounds this pass. Iteration over the initial maximum formula rank gives a uniform primitive-recursive bound for the complete operation. The bound need not be elementary. That distinction is exactly why this route is suitable for the stated PRA metatheory but would not by itself prove an EFA-internal transport.

All local checks here are primitive recursive. For a fixed input proof, the computed traversal records and their calculated bounds form finite lists. Quantifier-free induction can verify the product of their local checker obligations along those lists. The inductive assertion concerns a computed finite list, with source parameters free. It does not quantify over all proofs or over an unbounded truth predicate. This supplies the required interpretation of the manuscript's internalization paragraph.

The Hilbert adapters also have the required scope. The side context consists of closed universal premises, so generalization has the needed freshness property. Equality replacement is reduced by structural recursion on terms and formulas to finitely many universal equality axioms for the function symbols in use. Symmetry gives the reverse direction needed in implication antecedents; fresh eigenvariables handle binders. The newly printed induction-witness symbols are included in the finite signature. Logical axioms use finite templates and structural identity proofs.

After cuts are removed, the end formulas have only existential prefixes over negated quantifier-free matrices. Backwards inspection of each cut-free inference leaves only such residual prefixes and quantifier-free descendants. Hence no universal introduction remains. Assigning zero to the remaining free variables is legitimate. Labeling each residual prefix by its original axiom and the tuple instantiated so far preserves the source of each final matrix. A merged set occurrence may carry several labels. This produces actual closed instances of the original matrices, including empty-prefix instances.

The truth-table contradiction is sound. Under an assignment satisfying all collected original matrices, every residual nonempty existential prefix is provisionally false. At the last existential step, the introduced instance is the negation of a collected true matrix and is therefore false as well. Earlier existential steps leave false residual prefixes. The other rules preserve the existence of a true disjunct. Complementary or truth leaves have a true disjunct, while the final sequent has none. Every assignment to the finite atom list can be checked by a primitive-recursive finite enumeration. No assertion that this provisional valuation is a first-order model is needed.

## The equation calculus and its fixed arithmetic certificates

The auxiliary nine-rule calculus has actual earlier equations as premises. In particular, Goodstein uniqueness receives the three equations

```text
F(0,a) = G(0,a)
F(Sn,a) = W(n,F(n,a),a)
W(n,G(n,a),a) = G(Sn,a)
```

and concludes `F(n,a)=G(n,a)`. There is no temporary induction hypothesis admitted as an equation. Its ordinary-PRA soundness follows from quantifier-free induction on this equality. Its H11 implementation is checked separately below.

`check_independent.py` reconstructs function arities, term contexts, all nine inference rules, capture-free simultaneous substitution on the binder-free terms, and the exact three Goodstein premises. It reconstructs the four intended endpoint descriptions directly from the displayed recursion definitions. It imports no candidate module. It checks the input DAG has only backward references, then checks each expanded proof row in its own proof list.

The replay passed all 1,990 DAG nodes and 822 proof rows:

| Seed | Rows | Exact endpoint |
|---|---:|---|
| Equality diagonal | 73 | `E(x,x)=1` |
| Successor subtraction | 43 | `SUB(Sx,Sy)=SUB(x,y)` |
| Equality at zero | 34 | `E(x,0)=N(x)` |
| Equality mask | 672 | `M_E(x,y)(x)=M_E(x,y)(y)` |

The combined row histogram is 44 RECS, 148 DEF, 41 REC0, 271 TRANS, 167 CONG, 47 SYM, 28 GOODSTEIN, 52 SUBST, and 24 REFL. All 822 individually corrupted rule tags were rejected. Ten additional controls reject forward references, free variables outside their context, wrong congruence arity, a successor DEF row, incomplete substitution, a mismatching transitivity middle, the wrong recursion parameter count, an absent Goodstein parameter slot, an incorrect Goodstein step, and an unnormalized composition with a nullary outer function.

Those last two arity exclusions are features of the auxiliary calculus and are not restrictions on the ordinary PRA language. The paper explicitly supplies the dummy-parameter and nullary-normalization transports discussed below.

## Boolean masks and arbitrary function symbols

The proof of the general mask identity uses no induction on the semantics of `F`. For normalized Boolean `b`,

```text
M_b(F(x1,...,xk)) = M_b(F(M_b(x1),...,M_b(xk))).
```

At `b=0`, both outer masks reduce to zero, regardless of the enclosed terms. At `b=1`, the inner and outer masks reduce to their arguments, leaving the same untouched application of `F`. The paper derives this split with `b=N(z)` and then substitutes `z=N(b)` using the already-proved normalization equation. This also covers a nullary `F`; the two applications are already identical. It does not require inspecting the primitive-recursive description of `F`.

For a conjunction `g` of equality antecedents, the fixed equality-mask seed and the Boolean equation `AND(g,e)=g` yield `M_g(x)=M_g(y)` for each assumed equality atom `e=E(x,y)`. The arbitrary-function mask identity transports these equations through congruence. Applying the identity again to `E`, replacing the two masked arguments by equal ones, and using the diagonal seed gives `M_g(E(s,t))=g`. The Boolean implication identity then yields the required conditional equality axiom. The empty conjunction is one, so zero-antecedent and zero-arity congruence cases are included.

This repairs the possible weakness of a finite collection of Boolean examples. The argument supplies a uniform proof constructor for a variable number of atoms and every finite-arity function description. The four certificates are fixed arithmetic inputs to that constructor, not a bound on how many logical atoms may occur.

The Booleanizer must use the same equality term `E` even when an endpoint is syntactically zero. Otherwise substitution would require an extra compatibility proof. The pinned text explicitly makes the uniform choice, so Booleanization commutes syntactically with term substitution. The zero certificate is used later for successor separation. Successor injectivity follows from the two substitutions in the successor-subtraction certificate.

The independent finite stress checks include 66 opaque-symbol mask cases, comprising arities zero through 32 and both Boolean values. These are symbolic normal-form checks, not evaluations of `F`. They support the branch calculation. The general proof still rests on the two-case construction in the manuscript.

## Quantifier-free induction with all parameters

Let `p(n,a)` be the Booleanized source formula. The witness construction is

```text
d(n,a) = p(n,a) AND NOT p(Sn,a)
w(0,a) = 0
w(Sn,a) = Sel(d(n,a), w(n,a), n)
D(n,a) = d(w(n,a),a).
```

Here `Sel(0,x,y)=x`. Thus `w` retains its previous value if there is no descent at `n`, and records `n` if there is one. The selection identity for an arbitrary term context `H` follows by the same two-case rule, leaving `H` untouched. Applying it to `d` yields

```text
D(Sn,a) = D(n,a) OR d(n,a).
```

The invariant

```text
R(n,a) = p(0,a) AND NOT p(n,a) AND NOT D(n,a)
```

has zero base and satisfies

```text
R(Sn,a) = R(n,a) AND NOT p(Sn,a).
```

The step calculation uses only four normalized Boolean inputs. Its two sides both reduce to `p(0) AND NOT p(n) AND NOT p(Sn) AND NOT D(n)`. The independent checker enumerated all 16 assignments for this identity. Goodstein is then applied to `R` and zero with update `W(n,u,a)=u AND NOT p(Sn,a)`. All three premises are actual proved equations. This gives `R=0`, and therefore the universal quantifier-free witness matrix

```text
(A(0,a) AND NOT A(n,a)) -> (A(w(n,a),a) AND NOT A(Sw(n,a),a)).
```

This matrix entails the ordinary induction axiom in pure first-order logic. Given the induction base and its universally quantified step, any alleged counterexample at `n` supplies a descent at `w(n,a)`, contradicting that step. Generalize a fresh `n` and discharge the assumptions. This does not assign Boolean meanings to quantified proof lines.

The recursion descriptions for `p`, `d`, and `w` are built from the supplied finite syntax. Their arbitrary values are not evaluated. Free parameters remain explicit arguments. If the original formula has no genuine parameter, one unused parameter suffices for the equation checker's Goodstein rule, and simultaneous substitution removes it afterwards.

As an additional check of the displayed recurrence, the reviewer enumerated all binary sequences of lengths one through 12, extended each once to define the final descent test, and checked the witness implication at every relevant index. This covers 90,114 positions. It is a bounded sanity check of the indexing; it is not the uniform induction proof. A separate four-row equation fixture checks the base-context lowering, successor context, Goodstein application, and removal of an unused parameter by substitution.

## Nullary composition, tuple packing, and the H11 endpoint

The ordinary language permits `Comp(k,g,[])` when `g` is nullary. The auxiliary description grammar instead requires a positive-arity outer composition. The proposed normalization handles this discrepancy syntactically. After recursively normalizing `g`, it is either `Zero(0)` or a composition of positive-arity `h` with nullary components. Recursion cannot itself have arity zero. Replace `Zero(0)` by `Zero(k)`, and lift each nullary component recursively in the second case. Defining equations and component congruence prove that this lift ignores its new arguments and equals the original nullary application. This works also for `k=0` and nested nullary compositions. It never computes the natural-number value of `g()`.

In the H11 compiler, a nullary composition ends with right composition by `Z`. It is therefore constant under arbitrary right substitution, by associativity and `Zu=Z`. This constancy is needed for the term-substitution lemma. A nullary CONG row needs only reflexivity. I found no omitted zero-arity use of an empty tuple projection.

For nonempty contexts, `pack([f])=f` and longer packs are right-nested pairs. Thus the projection tuple reconstructs `I`. With one or more real parameters, the context `(n,a)` has the shape `P(n,pack(a))`, and the update context `(n,u,a)` has the shape `P(n,P(u,pack(a)))`. These are exactly the `B`, `T`, and `D(f)` interfaces in the derived recursion and Goodstein proofs.

For zero real parameters, the manuscript supplies a separate adapter. With `e=P(I,Z)` and `w=h* P(L,LR)`, form the generic recursion `x` for `g*,w`, and set `f=xe`. Then

```text
eZ = BZ
eS = Te
P(L,LR) D(x) e = P(I,xe).
```

Together with constancy of `g*`, these give exactly `fZ=g*` and `fS=h*P(I,f)`. The generic two-input iterator is not silently treated as a unary function. The no-parameter Goodstein case instead uses the unused parameter trick, so its premise contexts remain those of the stated checker.

The removed right-unit schema is also accounted for. Pair extensionality first yields `Ia=a`, then `BI=B`. Postcomposing `J(a,Z)B=a` by `I` and using `BI=B` gives `aI=a`. Later uses are finite derivations from H11 rather than an extra axiom.

The final equation compiler produces `Z=SZ` from `0=1`. The paper correctly performs a further conversion to the machine's required `Z=S`. Under `Z=SZ`, both `Z` and `L` satisfy the same iterator equations with base `Z` and update `S`. Uniqueness gives `L=Z`. Right composition with `P(I,Z)` gives `I=Z`, and then `S=SI=SZ=Z`. Symmetry supplies the stated target. The raw numerical target is consequently `E(0,5)=82`, not the code of `Z=SZ`.

I independently replayed four later supplementary H11 certificates in `check_horn.py`. This checker reconstructs the eleven schemas and their types and permits only AX, MP, and the explicitly listed input proof premises. It imports no candidate module. It rebuilds the ordinary fixture endpoints using this review's equation checker, then computes their H11 images using the paper's tuple and recursion conventions. It checks all the supplied four-variable context equalities too.

| Supplementary certificate | H11 rows | Open input proofs | Exact targets |
|---|---:|---:|---:|
| Generic recursion | 4,972 | 0 | 5 |
| Generic Goodstein | 7,354 | 3 | 1 |
| No-parameter example | 18,995 | 0 | 14 |
| Parameter example | 15,908 | 0 | 16 |

All 47,229 rows and all 36 endpoints passed. The three Goodstein inputs are exactly its base and two step equations. Each of the other certificates has no input proof premise. A fabricated twelfth schema was rejected in every replay. These files were produced after the candidate freeze and are additional evidence. They are not retroactive premises of the frozen manuscript. Their exact compressed and uncompressed hashes are recorded in `horn-receipt.json`.

## Reverse numerical interpretation

The reverse construction cannot require arbitrary numerical axiom parameters to have been emitted by the forward symbolic encoder. The manuscript avoids that requirement. It decodes a raw natural number structurally by its residue and inverse pairing. Children of each positive composite code are smaller than the parent. Unused residue-one atoms decode to `Z`. The sole composition collision is `C(0,0)=0`, and the ordinary pointwise equation `ZZ=Z` supplies the needed correction at that node. There is no claim that re-encoding a decoded raw input reproduces it exactly.

Formula positions are handled separately. Every genuine H11 axiom is an equality or a curried implication with equality antecedents and an equality result. Every equality code is two modulo four and at least two. Modus ponens on such a spine therefore consumes exactly an equality minor and returns the remaining spine. This excludes the raw zero implication alias and the value one from genuine H11 proof lines. The finite spine annotation supports the ordinary formula translation.

Under the ordinary interpretation, `J(a,b)` becomes a primitive-recursive iterator using the two pairing projections. The final uniqueness schema follows by ordinary quantifier-free induction on

```text
a*(p(n,u)) = K(n,u).
```

The parameter `u` is explicit. The two implication assumptions are closed pointwise equality formulas, so the generalization/deduction step has the required freshness condition. Ordinary pointwise congruence transports the raw-code collision corrections even under implication antecedents. The target `E(0,5)` gives `forall x, 0=Sx`, whose instance at zero contradicts successor separation.

The pairing facts are fixed finite ordinary-PRA arithmetic proofs; the manuscript states their quantifier-free induction invariants. Their size does not depend on the supplied H11 proof. They therefore do not require uniform normalization of arbitrary primitive-recursive functions. I found no circular use of ordinary consistency in either direction.

## Reproduction, records, and limits

From this review directory, with Python 3.12:

```text
python -B check_independent.py
python -B check_horn.py
```

The first command reads only the pinned seed data and paper. The second reads the author's supplementary gzip certificates and their historical ordinary fixture descriptions. The complete inputs are copied byte-for-byte under `inputs/`, so the replay needs only this review directory and the Python standard library. Both commands write only reviewer receipts in this directory. The source notes and all PRA/EFA freezes were left unchanged.

`receipt.json` binds the seed replay and finite edge checks. `horn-receipt.json` binds the supplementary H11 replay. `MANIFEST.json` records all review files and the exact external inputs, so a different source version cannot inherit this review silently.

The absence of a blocking finding is an assessment of the specified paper proof, supported by independent finite replays. It is not a claim that the whole theorem has been checked by a proof assistant. It also does not transfer the result to EFA, to any smaller consistency presentation, to a compressed history predicate, or to a different transition table. The machine part still depends on the separate physical implementation proof and its exact table bindings.
