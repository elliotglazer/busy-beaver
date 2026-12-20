# Audit of the 194-state Zermelo machine

The fifteen independently expanded expressions in `check.py` in the evidence archive give the exact postfix word. The physical check reconstructs the machine from the NF130 table and the supplied grammar. A second traversal checks the file requests separately. These tests address the finite implementation. The unbounded proof and the internal satisfaction construction are in [the paper](Z194.pdf).

## Changes from the 195-state trial

* Row 4 is $D(0,c)\doteq c$, with **positive** $c$, replacing $D(0,b)\doteq b$. The upper interpretation verifies this directly. In the lower argument row 12 supplies a positive left source even for $a=0$, and rows 5, 9, 10 and 12 give the positive alias $\ell[\mathsf{L}_1[x]]$ at each $x$. These steps and the initial pair congruence use no diagonal rule. Therefore every quotient point has a positive representative before the first use of $D(0,x)=x$. This restriction is harmless.
* Row 6 is $D(D(M(a,b),c[a]),1)\doteq M(a,S_c(b))$. Equality is symmetric in the upper interpretation. Both raw sides have positive outer action labels and hence positive names, so even the preliminary positive reversal suffices below. The separated column still has one name independent of the tested member $a$.

The power and product rows share a bound. For the special product at the closed point, the interpretation recodes the pair of two copies of the countable hull as the empty object. This makes its subset obligation harmless. In the other direction closure of this one column supplies Infinity. Sections 4–6 of the paper give the details, including satisfaction for arbitrary coded Separation instances.

| Check | Result |
|---|---|
| Working states after reconstruction | 214, 211, 194 |
| Boot moves | 431118 |
| Minimum launch expression | 238 |
| Arithmetic windows covered | 3984 of 3984 |
| Rows, symbols | 15, 326 |
| Table SHA-256 | `4bcac70d7f94a4604d01d22bf5331456624650968f076c358cdb256a635ff91e` |
| Concatenated word SHA-256 without line breaks | `6d51ad55e5fe2b0995d833d4a98a66b93959a1599f65439a7647ea2fb0036cd6` |
