# Limit club Berkeley in 511 states

[Transition table](machine.tm) · [Regenerator and second replay](make.py) · [Assignment choices](colors.json) · [Receipt](receipt.json)

Let T be ZF with a limit club Berkeley cardinal. The precise club, embedding and quantifier conventions are those of the [516-state proof](../numerical-records-20261206/berkeley516/proto516-proof.md), including its [choiceless argument](../numerical-records-20261206/berkeley516/choiceless-proof.md). This implements its same sentence. Nothing changes in the strength argument.

## Proof of the change

First run the old generator with the least admissible variable label at each binder. The result reproduces the SHA-256 of the 516-state table. Number the nonfixed choices in traversal order from zero. At choices 2 and 8 use the second admissible label instead. Exclude live free labels, the fixed interface labels where needed and the three macro scratch labels. Recompute all subsequent admissible labels using the new environment. Replaying the emitted operations and resolving each variable to its binding depth gives the same normalized closed formula in both builds. This last check includes the unchanged native fragment. It would detect capture even if simple freshness at one occurrence did not. The altered labels cost one fewer operation and improve the sharing of address subtrees. There are 952 operations and a maximum address depth of 85, with at most seven consecutive zeroes.

The second replay reads the submitted bytes directly. It checks both arms at all 61 ordinary runtime states against the donor, with the corresponding root and state renaming. For each of 627 required decoder contexts and each input bit, enumerate the two outer bits of the five-cell window. Step the actual table until an exit with the required head, state and entire tape contents, including the specified erasures for a jump. At a child control require the same test recursively on its strictly smaller instruction tree. The replay rejects departure from the window before a valid exit. It accepts 4,772 one-step, four two-step and 240 three-step cases. The first 127 startup frames also agree at the dispatcher. There are 1,022 arms on states 0 through 510. Only state 156 on bit 1 enters halt 511.

These finite checks give the same register action by induction on the tree, then the same interpreted search by induction on completed operations. The only change at the logical interface is a fixed conversion of bound names and the verified classical normalization. The conversions have fixed ordinary proofs in both directions. A halt history of length t has at most t positive-duration dispatches. The predecessor's elementary extraction in EFA therefore still prints an ordinary T-refutation, with the new fixed constants. Internally T applies the same witness compilation and enumeration to infer Con(T) from nonhalting. Thus EFA + Con(T) proves survival through any proposed bound b and prints that finite calculation in T. A T-proof of BB(511) = b would then give a T-proof of nonhalting and hence of Con(T), excluded by formalized second incompleteness. This is a paper argument with executable finite checks.

## Reproduction

In an empty working directory run the following command with assertions enabled. Pass the [native compiler directory](../efa-row-bounds-20261129/i0-native) and a checkout of [Chang's donor](https://github.com/jamesyc/BusyBeaver/tree/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/I0-451) containing the pinned commit.

    python -B path/to/make.py path/to/i0-native path/to/BusyBeaver

The new table must match SHA-256 521a820cfe20c5dbb756a006b1aa0995a53cd1e4a101fb832810b29c8d376f4f and agree byte for byte with the saved artifact.
