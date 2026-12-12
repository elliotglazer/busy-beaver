# Independent review of the 421-state Woodin machine

The source and the paper argument agree. I found no blocking issue for the 450 to 421 change. The consistency transfer remains a paper proof.

## Formula and forward direction

On ordinals the guard means $j\ge i$. The conclusion compares $\operatorname{Hom}(g_i,g_j)$ with $i<j$. Failure on every pair of selected carriers therefore says that maps exist exactly for $j\le i$. Regularity gives the cofinal index set order type $d$, and the strong limit bound puts every selected carrier below size $d$. This is exactly [Wilson, Corollary 1.7(2), p. 4](https://arxiv.org/pdf/1907.00284#page=4). There is no uniqueness requirement. The relational homomorphism test has the same truth value as the function test by selecting one allowed image per vertex. Choice is an explicit conjunct.

## Converse

The cofinal subchain has no common strict upper bound in $d$, since such a bound would also strictly contain every member of the original chain. For each $i\in d$ there is consequently a selected $j$ with $j\not\subsetneq i$. This covers indices incomparable with the chain. At limit length, for $\xi<\eta$ the difference witness $b_\xi$ is in $c_\eta$, whereas $b_\eta$ is outside $c_\eta$. This proves injectivity. Sending each $X\subseteq a$ to $\{b_\xi:\xi\in X\}$ embeds $\mathcal P(a)$ into $\mathcal P(c_\eta)$ whenever $a\le\eta$.

The rigid sequence uses [Vopěnka, Pultr and Hedrlín, Theorem 2](https://www.dml.cz/bitstream/handle/10338.dmlcz/105005/CommentatMathUnivCarol_006-1965-2_2.pdf), which enforces identity on all endomorphisms. Each original graph belongs to $W$. Pulling a homomorphism back along the vertex renamings yields a subset of a product in $W$, hence a map in $W$. The renamings and original witness $d$ need no ranks. The same subset argument gives agreement on cofinal maps and well-orderings between ordinals. Regularity permits assigning disjoint bounded blocks and selecting strictly increasing positions past their ends.

## Replay

I ran the released regenerator with the c284f709 native compiler and 88c1fdbb donor. The table matched byte for byte with SHA-256 38ece66874ff17f90fbcb67f43d1235a0075e2fd900e5c1e28f05af78e09938e. The receipt matched after normalizing CRLF to LF. Replay checked 433 operations, 512 decoder contexts and 127 startup frames. The donor's [valueCode](https://github.com/jamesyc/BusyBeaver/blob/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451/ProofSources/I0451/Commands/Assembly.lean#L14-L28) uses the reserved three labels. Its pair test uses only Extensionality and the usual elementary set constructions. The named translation reads the designated diagonal membership code as falsity. All 16 explicit diagonal literals use that code.
