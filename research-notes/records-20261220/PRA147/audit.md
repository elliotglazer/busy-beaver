# Audit of the 147-state PRA machine

The literal table, printed rules and two independent traversals agree. I found no new gap in the nine-rule specialization. The unbounded claims remain paper proofs using the LT164 results cited in [the manuscript](PRA147.pdf). The scripts check finite data only.

## Reproduction

Run these commands from the extracted directory with Python 3.10 or later. No network, solver or third-party module is needed.

```
python -B -S check.py
python -B -S audit_pra.py
```

The first command independently builds the expected formula trees, reconstructs every transition from the NF130 table and the supplied recipe, executes the blank-tape launch, and checks the file and controller. The second parses each printed postfix expression in reverse against a separate set of target trees and checks 32,768 discriminator examples. The three SHA-256 digests are pinned below.

| File | SHA-256 |
| --- | --- |
| machine.tm | `1f7b6ac85fa5cebaf6ae07efb3c79aa6d80c22115c294f2a9737ecf9d7921c56` |
| word.txt | `add85909e8da34ac1d612175743b706bec68c21831b42d8becbe50c0f4a6396e` |
| paper.tex | `3d2bce3fc7ab576b9b94f8bc07a694ec0abcc15459ce3ae35325436d7c724f0b` |

## Literal result

There are 294 transitions on states 0 through 146. The only halt transition goes from state 44 reading zero to destination 147, writing zero and moving left. The working states are all reachable in the transition graph. The first rule is the iteration step. Row 6 equates the action of a composite label to successive actions, in that order. The remaining seven rules and their guards are unchanged from the previous nine-scheme construction. The shared witness is still \(h_c=T_c[0]\).

The two traversals use the same launch after 429,138 moves, with state 98 and physical head coordinate −10. The 50-cell window has local head index 39, padding 443, and seven register values \((0,0,9,0,30,0,49)\). The missing cursor is installed by the first exceptional test. Both checks reach 2,044 sites and windows with maximum span 333. The phase decompositions count 3,006 and 2,808 cases. The independent traversal covers 140,032 window and register-positivity combinations. Entry 1995 and the cursor test labels 2017 and 2027 are read from the assembled program. The two file checks include the 13 local identities for the unary operations. Universal correctness of each file request uses the file induction cited in the paper.

The 140-symbol word produces 90 values in ten launch blocks. The first 88 have minimum 28. The initial mode observes zero. The 90 following nips observe the shifted 88 values, the shifted header and six. The hidden two is exposed by the pop immediately before reset. The last row contains C, as required for the forced failed comparison and discarded output.

## Mathematical checks

* The pair is positive and injective. Inputs with second component zero and those with a nested pair there are disjoint. This gives the unshifted discriminator and row 4 for label zero. For a positive iterator label the value at input zero is independent of every equation on pair inputs. Quantifier-free induction by contraposition gives either constancy of the preceding map \(L\) or a \(w\) with \(L(w)=L(0)\ne L(Sw)\). Hence one choice \(T_c(0)=w\) works for all last arguments of the gate. In the raw name order \(c<T_c<h_c\). Point and map readings of the same raw name introduce no forward dependence.
* Row 1 has positive source since \(T_c>0\). Row 6 also has positive source when \(a=b=0\), because \(C(c,a)=I(a,c)>0\). Thus the direction of the composition equation still gives the common-source certificates and their reversals. Row 7 alone has an unconditional source that can vanish. Use \(b'=V(b)>0\) and compatibility at fixed label zero to transport its final argument. The lift \(\eta(x)=T_1[H_{V(0)}[x]]\) stays positive through both applications, allowing transitivity across zero via row 8. Both labels in each constructed pointwise pair are positive. Composition admits the second label zero used in \(d=C(i,0)\).
* With that alias, \(r[P(a,j)]=D(\ell[P(a,j)],a,j)\). At \(j=0,S0\) the identity iterator gives these projections before general projections are available. This suffices for the delayed-bit argument in LT164 §5.3. Its equalizer, swap, Mal’cev identity and discriminator split use the same gate point for a fixed label and varying last argument. Bit discharge uses first-slot congruence of the jump with target fixed. No iterator or constant label needs to vary by point equivalence.
* The represented equality test and induction give \(\ell[W(n)]=n\), then \(r[W(Sn)]=n\). Thus successor injectivity uses no predecessor assumption. The same induction on the left state component gives the fixed recursion template. Removing the oracle drops its two additional laws and corresponding ground template. The dispatcher still uses the free binary evaluator in its fixed syntactic theorem.
* For the numerical upper-bound inference, the outside theory uses the elementary graph printer to derive ordinary PRA consistency from ordinary consistency of the indicated system. The fixed proof inside the system uses the primitive recursive conservation transformation cited in [Simpson, §4](https://sgslogic.net/t20/papers/hilbert/node4.html). Only that fixed proof is needed outside. Excluding proofs of halting by soundness would require an additional hypothesis.

