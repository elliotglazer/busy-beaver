# Full Rosser Counting at 169 states

Let $C$ be ordinary recursively presented pure NF with full Rosser Counting on its native Frege naturals. Let $H$ assert that the 169-state table halts from blank. The two claims needed for numerical independence are

$$
\mathrm{EFA}\vdash H\longrightarrow\mathrm{Inc}(C),
\qquad
C\vdash\neg H\longrightarrow\mathrm{Con}(C).
$$

Here $\mathrm{Inc}(C)$ asserts existence of an ordinary syntactic refutation. The first proof must turn a supplied positive computation into such a refutation within an elementary bound. The second proof is a single fixed theorem of $C$. The construction below uses the [170-state calibration](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/counting170-cs181.md#full-counting) and the nested 173 packet in the [December 2 archive](https://github.com/wlad-svennik/notes/tree/72a78fe3fe0379f2fffd369b1da5b712d1013374/nf-machines-159-170-181). The physical comparison and lexical check for the changed table are required inputs. The argument from these checks to the numerical assertion is a paper proof using the same mathematical interpretation results as at 170.

## What changed

Use $P(x,y)=(x+y)(x+y+1)/2+y$. A postfix star takes the two entries $x,y$ in that order to $2P(x,y)$, and a plus increments the top. In formula position $2P(x,y)$ is implication and $2P(x,y)+1$ is equality of terms. In term position zero is the tester $T$, $2P(x,y)+1$ is application and $2P(x,y)+2$ is the witness term $H_0(x,y)$. Put $Kx=H_0(x,x)$ and $F=TT$. Thus $F$ has code 1, the abstraction head $FT$ has code 3, and formula code 3 is the goal $F=T$. Formula zero denotes truth with the usual equivalence for its self-implication.

The packet's letters Z, A, B, C push $0,c,a,b$ respectively. The last three are the countdown R0, accumulated parameter R6 and cache R4. The older census uses a different lettering. Read the two source fragments from PC 667 as follows.

| Part | 170 | 169 |
|---|---|---|
| Row 5 | `Z+B*+BBC*+*+Z*+BC*+*+*` | `Z+B*+C*+Z+C*+Z*+C*+*` |
| Start of row 6 | `Z+Z*+` | `Z+++` |
| Next token PC | 1006 | 929 |

In the new row the initial `Z+B*+C*+` yields the equality $Fa=b$. The next `Z+C*+Z*+C*+` yields $(Fb)T=b$. The last star forms the implication

$$
G(a,b)\quad=\quad(Fa=b)\ \longrightarrow\ ((Fb)T=b).
$$

Both row-six prefixes give exactly 3 since $2P(1,0)+1=3$. Each expression consumes only items pushed by itself and leaves one output, preserving the lower stack. In particular the abbreviation $FT$ here concerns term code 3. It introduces no goal observation. The remaining tokens of the replaced subtree agree, ending just before PC 1938 in the old source and PC 1861 in the new. The surviving marker at position 9 and extensionality at 10, as well as the initial logical row with its one inner field and the dominated parameter $u\le a$, are unchanged. The two programs can have different proof payloads and different runs.

## A supplied halting history

Use the verified startup and arbitrary-register controller contracts. Reinsert the fixed 114 source instructions from the standard seed to PC 3. At the terminal comparison beginning at the relocated PC 2513, LEFT is zero. Restore the four cache tests through the first zero exit or all four successes, carrying the actual residual into the following clear loop in the latter case. Each completed physical phase consumes at least one step. In a $t$-step history the unary fields and offsets are $O(t+1)$. The fixed controller windows, balanced temporary increments, arithmetic scans and decreasing pure-jump ranks permit bounded checking of entire phases. Determinism and the phase exit contracts exclude a halt inside a continuing phase. A clear on a donor $v$ accounts for $v$ successes and a zero test. This gives an elementary list of source visits with the actual branches and values. Inside the splice use the checked postfix operations directly. Outside it the original source simulation applies.

At command boundaries attach derivation references to TOP, cache and the usable stack, using the zero theorem for the implicit tail. A batch instantiates ten fixed rows, now including $G(a,b)$. The final extensionality formula still bounds the return comparison as in the census proof. Movement copies references, a matching detachment joins two proofs and failure supplies the zero theorem. The comparison halt therefore supplies a derivation of formula 3. This direction may allow **all** emitted instances, including the last row when its second coordinate is zero.

Use one common existential chart of $C$ as in the [marked chart construction](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/sefa-bb-determination-20261127/axcount/chart-and-converse.md) and the upper interpretation in `calibration/Staged_Counting_Calculus.md` of the 173 packet. In particular this chart proves $F\ne T$ and

$$
R(x)\quad=\quad (F(Fx))T=Fx
$$

for every object $x$. Follow the [finite interpretation](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/sefa-bb-determination-20261127/axcount/finite-interpretation.md), naming term values in dependency order. One witness per raw witness code suffices, with $K$ at equal inputs and a separating argument otherwise. The proof of $G(a,b)$ specializes $R$ at the value of $a$. Under $Fa=b$, substitute $b$ for $Fa$ in $(F(Fa))T=Fa$, then discharge the assumption. This uses ordinary equality and functionality of application. It imposes no congruence on the witness operation. All other proof templates are unchanged. Goal 3 contradicts $F\ne T$. Eliminate the finitely many term witnesses and then the common chart parameters.

For the resource bound, the row parameters are registers or fixed expressions in them. The number of batch and proof references is elementary in the supplied history. If $m$ bounds all raw inputs and expanded row codes, decoding by sort uses at most $2(m+1)$ entries. The binary expansion of one code has at most $2^{m+2}$ nodes by strict subcode decrease, stopping at zero. The chart theorem and the new equality proof are fixed templates. Naming values, writing formula expansions and copying dependencies into an ordinary proof tree cost at most a fixed number of further exponentials in these bounds. Bounded induction checks the annotations and proof lines in EFA. No search for a detecting word occurs here.

## Nonhalting in the native number field

Work now inside $C$. Use the realizable census with the original side conditions on logic and with extensionality restricted to positive second coordinate. Replace only its fifth schema by $G$. The proofs in `calibration/Census_transfer.md`, `source_argument.md` and `MarkerProof.md` of the 173 packet apply to the new numerical rows with the following explicit substitution.

For a clean command boundary, a single zero-field batch drops row 10, caches row 9 and retains rows 8 through 1 above the entering TOP and stack. Eight NIPs remove the known prefix. The two sweeps and MODE zero reset the payload as before. Row 3 still gives a K seed $h$ at least as large as any prescribed $b$ by using outer increment $b$ with cache and inner field zero. Select the seed by its unchanged position and swap it into cache. To realize $a,b,c,u$ with $u\le a$, put $i=h-b$. Use selector $i+c+2$, outer increment $u$, then $i$ zero fields, field $a-u$ and any required trailing zeros. At batch $i$ the two countdowns are $b,c$ and the accumulated value is $a$. The initial countdowns $h,i+c$ both reach that index. The first eight rows are retained even in the final batch. Positive residual carry falls strictly under the zero-field cleanup commands because the marker put in cache is positive. Count the known prefixes and extract the selected occurrence. Use $c=0$ for the ninth row and $c=1,b>0$ for the tenth so the latter survives another batch.

For any raw term $x$, set $d=2P(1,x)+1$, the **syntactic** code of $Fx$. Choose $a=x,b=d,c=u=0$ for the fifth row. This is allowed even at $x=0$. Its antecedent is literally $d=d$. For the reflexivity proof use row 3 to obtain $U=d$ with $U=(Kd)T$ and row 4 to obtain

$$
(U=d)\ \longrightarrow\ ((U=d)\longrightarrow d=d).
$$

The latter uses $a=U,b=c=d$ in the register notation, with $U$ here denoting its term code. Two detachments give $d=d$ and one more detaches $G(x,d)$, giving exactly $R(x)$. Thus the entire unconditional readback family is available **before** quotienting. No assumption about values of arbitrary off-diagonal witnesses occurs in this derivation.

The stacks, marker lower bounds, numbers of inner fields and rank changes used to concatenate the row and MP constructors are unchanged. The three-epoch synchronizer uses those bounds and effects, permitting arbitrary incoming proof data. As in the [native cofinality argument](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/sefa-bb-determination-20261127/axcount/native-lower.md#native-cofinality-and-numerical-clocks), packing a finite proof, advancing to its synchronized word and simulating each command are internal arithmetic constructions. Earlier detection already suffices. Nonhalting therefore rules out a derivation of 3 in the realizable calculus.

Apply the same native countervaluation and quotient argument. The dominated logical schema is unchanged. Euclidean equality, K and the two application congruences give the equality classes and application. For a missing extensionality instance with second coordinate zero and first coordinate $x>0$, use the witness for $(0,x)$ and symmetry. The diagonal is unchanged and the new row uses no witness constructor except through its freely chosen inputs. All classes satisfy $R$ by the derivation above. The staged lower proof now applies with $F=TT$, $FT$ the abstraction head and $F\ne T$. In particular $y\mapsto Fy$ on $\operatorname{im}(F)$ has left inverse $z\mapsto zT$ on its range. The unchanged tester and abstraction argument gives $BT\ne T$ for $B=FT$, so $T$ lies outside the image. If $F$ mapped the image onto itself, the image would be closed under $z\mapsto zT$. Starting at $B$ in the image, three such steps give $((BT)T)T=(T(KT))(TT)=T$, a contradiction.

This gives the same finite algebraic hypotheses for the counted function interpretation, the counted NFU interpretation and the passage back to pure $C$. Use the [finite closures and native countable model argument](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/sefa-bb-determination-20261127/axcount/native-lower.md). In particular an arbitrary internally coded comprehension axiom is compiled by lifting its variables to a common level, pulling back the atomic tests, projecting over the lifted domains and restricting the final fiber before removing singleton levels. Only finitely many closure and interpretation clauses need fixed translated proofs. This turns an alleged ordinary $C$-refutation into one in the finite algebraic language, excluded by satisfaction in the coded countable structure. The proof codes and this construction use the native strongly Cantorian number field throughout. This establishes the second implication for the ordinary presentation of $C$.

## Numerical consequence

By the [numerical proof transformation](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/December-11-bounds.md#the-two-proof-transformations),

$$
\mathrm{EFA}+\mathrm{Con}(C)\ \vdash\
\forall n\ \neg\mathrm{Pr}_C\bigl(\ulcorner BB(169)=\dot n\urcorner\bigr).
$$

Indeed consistency and the positive printer exclude a halt. Given a proposed proof of the displayed equation for a numeral, print in $C$ the bounded verification of this table through that many steps. Its full history has quadratic size in the numeral value up to a fixed factor. The claimed upper bound then gives a proof of nonhalting, and the fixed internal implication gives a proof of $\mathrm{Con}(C)$. These proof operations are elementary. Formalized second incompleteness excludes that proof under the stated hypothesis.

The separate conditional Zermelo entry also transfers under $\mathrm{Con}(C)$ by the [same 170 argument](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/counting170-cs181.md#full-counting). The new row construction is arithmetic. In Zermelo theory the countable proof and valuation argument still gives $\neg H\to\mathrm{Con}(C)$. The fixed $C$-theorem of Zermelo consistency gives the elementary implication $\mathrm{Con}(C)\to\mathrm{Con}(Z)$ by verifying any exhibited $Z$-refutation in $C$. Thus $Z$ has the required fixed internal implication to its own consistency. The external exclusion of a halt still uses $\mathrm{Con}(C)$.
