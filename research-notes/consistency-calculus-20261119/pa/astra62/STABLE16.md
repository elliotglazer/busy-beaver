# The sixteen-row PA presentation

The frozen source is cartesian-iterator16.sites.json (SHA-256 a6ed5c9be0ca49c0abd6020e74fdcb361261bc18a2d5ffdc65fefa91c36a26dd). Its sixteen schemas are printed in cartesian-iterator16.json. In the following notation, composition fg means f after g, <u,v> denotes pointwise Cantor pairing, e=<p,q> for the two projection descriptors, E(a,b)=eq<a,b> is pointwise numeric equality, and a≡b is the truth-valued global equality G(a,b). F is numeric zero, S(a)=succ a, a[t]=a<t,e>, L(t)=<p,tq>. Write V(f,n,s)=It(f)<n,s>. All letters a,b,c,f,n,s in each row range over arbitrary closed raw descriptor codes, independently except for repeated letters.

1. F→a.
2. (a≡b)→((a≡c)→(c≡b)).
3. (a≡b)→(a→b).
4. (a≡b)→(ac≡bc).
5. (a≡b)→(ca≡cb).
6. (ab)c≡a(bc).
7. p<a,b>≡a.
8. q<a,b>≡b.
9. I(a,b)≡impl<a,b>.
10. Fa≡F.
11. E(a,b)→(c[a]→c[b]).
12. a[F]→((a[d(a)]→a[S(d(a))])→a[b]).
13. E(V(f,F,s),qs).
14. E(V(f,S(n),s),f<V(f,n,s),ps>).
15. (pa≡pb)→((qa≡qb)→(a≡b)).
16. (aL(c)≡b)→(d(a)c≡d(b)).

External to the sixteen rows are the published restricted rho implication schema, MP, the theorem-level right-composition rule, the proof of zero, and the source enumeration/stack conventions. A proof of global equality is valid at every environment. No rule permits replacing it with equality only at the current environment. The semantic interpretation of It and d is first-order graph-by-graph inside ordinary PA as detailed in ITERATION.md and CARTESIAN.md. Raw syntax includes unassigned codes. Neither identity law is assumed for arbitrary raw descriptors in the forward proof.

## Derived cartesian laws

Fix z and put H=p<z,F>. Row 7 gives H≡z. Feed that theorem twice into row 2 with a=H,b=c=z to get z≡z. Symmetry and transitivity now follow by row 2, including under implicational hypotheses. Projection congruence and row 15 derive pairing congruence: to compare two pairs compare each projection, then use rows 7 and 8. Likewise (using rows 4,5,6) the two projections of <a,b>c agree respectively with ac and bc; hence <a,b>c≡<ac,bc>. Taking a=p,b=q shows pe≡p and qe≡q directly from 7,8. For any h, the projections of eh equal ph,qh by associativity and pe≡p, qe≡q. Row 15 therefore proves eh≡h for arbitrary h.

Call u stable when u e≡u has a derivation. The grammar needed for the forward translation has the following closure properties.

- e is stable by the left law. p and q are stable by projection. F is stable by row 10.
- If v is stable then kv is stable for any raw head k, by associativity and row 5. The head k may be a projection, a numeric primitive, an iterator, a compound arithmetic descriptor or an arbitrary predicate.
- Pairing preserves stability by derived pair distribution and congruence. Implication preserves it by row 9 and the composition case. Stability is invariant under proved global equality by row 4 and transitivity.
- L(e)=<p,eq>≡<p,q>=e by the left law (here eq means e composed with projection q). For stable a, therefore aL(e)≡ae≡a. Row 16 with c=e,b=a yields d(a)e≡d(a).
- No stability claim is required for an arbitrary bare raw term, a bare It(f), or the values of schema metavariables under all substitutions. Numeric arithmetic primitives occur with a stable input in translated terms. An arithmetic iterator appears as It(f) applied to a paired input. To substitute an environment morphism h, its components are translated variable projections, F, or previously built stable terms, so h is stable. A translated predicate under a fresh variable is built by the same recursion, with shifted coordinates obtained by composition on the right with q. Zero test, predecessor, addition and multiplication are used on paired or translated arguments. The universal predicate uses application a[t]=a<t,e> and d(a), both stable on the inductive inputs. Use T*=I(F,F) as the true translated term, including in the iterator zero test. It is both stable by these clauses and a theorem by implicational identity. No stability of bare numeral zero is needed. Right normalization of a proof-construction expression u e is used only via these clauses. The reverse PA graph interpretation may use actual identity of the interpreted e on N, since Cantor pairing is bijective there.

The row 16 naturality/congruence replacement also has a scope condition. For arbitrary a,c, row 16 with b=aL(c) uses only global reflexivity and gives d(a)c≡d(aL(c)). For stable a,b with a≡b, stability gives aL(e)≡b, so d(a)e≡d(b); now stability of d(a) yields d(a)≡d(b). This is enough for congruence steps on translated predicates. It supplies no general equality d(a)e≡d(a) in the raw syntactic calculus.

This is a paper derivation of the stated stability invariant. A separate source/dispatcher proof must still track generalized selector offsets, preservation of arbitrary cache and exact search-word extraction. The PA196 source-splice backend has 6,599 instructions and 285 distinct nodes. Maximum tree depth is 71. None of these is a two-symbol machine state count.

