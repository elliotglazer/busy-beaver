# ZFC with one subtle cardinal in 309 states

[Binary blank table](replay-shared-candidate.tm) · [Replay receipt](replay-shared-receipt.json) · [Regenerator](make.py) · [Layout](layout.json)

The table has 309 working states, 618 binary transitions and a single transition to halt. Its SHA-256 is `93d13545aa509351f25633339bdd10ff27db342e19acc6b9830262d2356c93e6`.

## Source and proof transfer

This is a permutation of conjuncts in the first-order sentence used in [the 315-state construction](https://github.com/elliotglazer/busy-beaver/tree/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/numerical-records-20261206/subtle315). In [the two-witness argument](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/numerical-records-20261206/subtle315/factored-proof.md) use flag 35, with y the smaller witness and x the larger. [The foundation-free proof](https://github.com/elliotglazer/busy-beaver/blob/77450d821cd2cfb3ef25f144534ccd460480517b/research-notes/numerical-records-20261206/subtle315/foundation-free-proof.md) applies unchanged.

After verifying the prior variable scopes independently, the regenerator compares the exact multisets of conjuncts in each of the two alternatives. The first is the conjunction of the rank condition for y, inclusion of y in x, disequality, and membership of y in B. The other is nonmembership of y in B and membership of y in x. Only the order and association change. This is a fixed propositional equivalence under the same quantifier prefix. The printer selects binder labels by offsets [5,1,4,0,0,0,0] in the ordered lists avoiding all live labels and reserved registers. The layout is a binary tree of sequences of complete macro calls. Reassociation keeps their order. The replay compares the actual resulting formula with the source under de Bruijn decoding and checks the preserved incoming stack and initial truth code. It checks both arms of the decoder against the same native instructions, compares 127 complete startup frames, then verifies that every covered arm commutes with quotienting. The result uses 98 operations. Height 85 and maximum zero run 7 are within the inherited limits.

The donor's fixed interpretation, formula printer and EFA computation bounds therefore apply with the revised constants. For T equal to the indicated ZFC extension, EFA proves that a halting history yields an ordinary T refutation. In T, nonhalting entails ordinary Con(T). As in the predecessor's argument, EFA + Con(T) consequently proves that no T proof gives a numeral value for BB(309). The uniform metatheoretic steps are paper arguments. The finite replay checks the implementation.

## Reproduction

With Python 3.10 or newer, pass the [native compiler directory](https://github.com/elliotglazer/busy-beaver/tree/c284f70945681f51bd42ba4b390acf6010967262/research-notes/efa-row-bounds-20261129/i0-native) and a local checkout of [the donor repository](https://github.com/jamesyc/BusyBeaver/tree/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451) containing the indicated commit. The regenerator reads the saved layout next to it and writes the new table and receipt in the current directory. Run in an empty scratch directory to compare independently with the saved files.

```sh
python -B path/to/make.py path/to/i0-native path/to/BusyBeaver
```
