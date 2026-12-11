# A direct 141-state machine for Peano arithmetic

**Research note for discussion.** For the complete finite replay, run `python3 -B check_all.py` in this directory with Python 3.11 or later. Only the standard library is required. Use an interpreter with assertions enabled. The entry point checks the manifest, simulates the entire blank tape against the stated configurations and runs the separate program verifier. A changed initial action is used as a negative control. No network access or file writes are needed.

Assume ordinary syntactic consistency of first-order PA. In classical ZFC the proposed conclusion is that PA proves no specific numeral upper bound for blank binary Busy Beaver runtime at 141 or more working states. The proposed internal result in classical first-order PRA equates existence of a halting trace for the supplied table with existence of a PA refutation. Its two directions are written proof obligations.

1. [Statement and imports](REVIEW.md) defines the conventions and external argument.
2. [Direct construction](DIRECT.md) covers simulation, the command compiler and the unbounded enumeration. Read it with [the inherited proof transformations](predecessor/README.md).
3. [The literal](machine141.tm) starts at state 0 on an all-zero two-way tape. State 141 halts. Each row is source, input bit, written bit, direction and destination. [Formula word](formula141.txt), [register program](arithmetic.py) and [verifier](check141.py) specify the finite correspondence.

The 132-state construction via a model of pure NF answers a separate numerical question with a different external input. It is not used here. No formal certification of this literal or independent human review is claimed. GPT-6.3-Astra assisted with construction, proof, programming, AI review and drafting. Humans directed the research.

## Checks and limits

The direct tape reader checks every cell at move 11,832. The register verifier checks 1,564 instruction and window pairs and both return paths for every test. It rejects 16 table changes and a deliberately different arithmetic program. Finite observations cannot establish that every proof is eventually tested. Please examine the two translations for arbitrary induction formulas, the variable-conclusion proof predicate and the residual bound near the selected cursor. See [licensing for the earlier implementation](LICENSE-Apache) and [the register architecture](LICENSE-Chang).
