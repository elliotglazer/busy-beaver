# ZFC plus $0^\#$ in 337 states

This is a compression of [maxilism's 339-state machine](https://github.com/maxilism/busy-beaver-research/tree/105a508ab3e6a1fd0402020d864da0129cb0f91c/support/verification/bb-x-2/zfc-0sharp-339-milestone), licensed by the source as CC BY 4.0. See the [upstream proof](https://github.com/maxilism/busy-beaver-research/blob/105a508ab3e6a1fd0402020d864da0129cb0f91c/support/verification/bb-x-2/zfc-0sharp-339-milestone/PROOF.md) for the theory, including the precise $0^\#$ convention. The modified address graph preserves the register program at every instruction. The theory, guards, enumeration and logical calibration are unchanged. This transfer is independent of whether the underlying consistency theory is true.

Use [machine.tbl](machine.tbl) or the equivalent extended-TNF [machine.tm](machine.tm), start in working state 0 on a blank two-way tape and count the halt as the last move. There are 337 reachable working states and a single undefined action at state 44 on zero. SHA-256 of the multi-line table is 59057231b4e817f1e906b513e27b950b72f85212c1a378754ab3625089a703bf.

## Reproduction

Run Python 3.10 or later with assertions enabled, passing the upstream zfc-0sharp-339-milestone directory at the linked revision, with original LF file bytes.

    python -B verify.py PATH-TO/zfc-0sharp-339-milestone

The script checks the upstream digest manifest and its entries before importing the pinned modules. It uses the original DAG builder, physical core checks, controller audit and parsers. Separate code rebuilds the changed DAG and both literal encodings' common table, runs both blank tapes to the first clean command fetch, and compares the **observed** physical command and all successors at every site. The last comparison protects against a verifier allowing alternative bypasses on the two sides.

## Reuse of an existing three-part sequence

Use compact node numbers of the original builder at seed 6 with the supplied axiom order and depth settings. In the original graph, node 322 is the concatenation (90,(70,(78,319))). The same sequence is obtained by (91,319), since 91 is (90,79) and 79 is (70,78). The two old internal nodes 320 and 321 become unreachable. No other logical change is needed.

The single replacement is specified by the dictionary named changes in [verify.py](verify.py). Compact node count falls from 304 to 302, with maximum depth 63 preserved. The machine reuses the original implementation of unchanged subtrees, including its context-dependent state sharing. New internal nodes descend leftward on the tape, matching the address convention. The verifier compares the renumbered reachable graph to the submitted table. No presumption that a reassociation preserves a jump is needed. The paths are checked after the change, including all increment, decrement and jump targets, in both register orders and both clear-loop conventions. Both home-guard checks pass.

## A direct simulation proof

Let $H_k$ express the existence of a finite blank-tape halting history of the specified $k$-state table, with a flat history recording the visited interval. The new machine satisfies
\[
\mathrm{EFA}\vdash H_{337}\leftrightarrow H_{339}.
\]

The initial 7,263 steps put both machines at site 12 with the prescribed physical registers and window width 40. At step 71,839 both are at site 21 with logical registers $(2,0,0,0,0,0,0,0,0)$ and width 181. The two checks compare the whole tape, state and head. There is no early halt. From here couple root visits at the same site number, the same unary register file and the same width $W\ge 181$.

The original window verifier succeeds on all 9,004 addresses at widths 63, 64 and 181 on both tables. The additional check at width 80 runs the actual transition from the corresponding address in each table and records one of the following outcomes.

* A direct jump to a specified site with exactly the canonical next window.
* A specified physical register selector at the gate. For an increment it records the return site on success. For a decrement it records both the nonzero and zero return sites. Each recorded return checks the entire resulting window.
* The undefined action.

The observed lists agree entry by entry. There are 20 direct jumps, 8,983 selectors and one halting address. A jump or halt never crosses the gate. On every outward selector crossing the adjacent padding bit is one and the selector executes a leftward unchanged self-loop on one. At return the states 27 and 28 have the corresponding rightward self-loop on one. Thus adding any number of one cells just before the gate lengthens those traversals and leaves the recorded result intact. This establishes the same check at every larger width by insertion of padding, not extrapolation from a sample of widths.

The exterior is identical under the core relabeling checked by the pinned verifier. One may see this independently by reading the file from the gate outward. It has two gate zeros, then nine blocks of $v+1$ ones followed by a zero. Selectors skip runs and step down once at each zero. After the two gate zeros and the chosen number of blocks, the selected block starts in copy0 for increment or state 2 for decrement.

* On increment, copy0 scans the run. At the first separator it fills the cell with one and enters copy1. Across a separator followed by a one the pair of states changes 01 into 10, thereby moving the rest of the file one cell outward. At the final separator followed by blank it writes two ones and state 3 erases the inner one, starting the success return at a new zero marker.
* For a successful decrement, state 2 passes the first one and state 3 erases the second one. This starts the same success return, with a marker in the shortened block.
* On a singleton block, state 3 sees zero instead, so the zero branch scans inward in state 6 and skips separators by states 2 and 3. At the double zero the machine enters state 28 on the first padding cell with no changes.
* On the success return, state 5 at a one locates the adjacent outer marker, then 4, copy1 and 3 exchange the marker with the inner one. At a separating zero, state 5 instead steps across it. The previous marker stays as the new separator and the next block is processed in the same way. At the two gate zeros state 4 fills the inner gate zero and enters state 27. Thus the success return moves the gate one cell outward and extends the padding by one. For the increment the additional one beyond the last separator supplies the outermost shifted block.

Each crossing has cost linear in the tape span. The two machines therefore return in the same state with identical files and padding lengths. Adding the extra one on a successful return is compatible with the recorded window transition by the same self-loop argument. Combining this with the finite checks gives the coupled successor, or the same halt, at every command.

For precision, the arithmetic verification can also avoid computing any unbounded register behavior. In a history of length $t$ there are at most $t+1$ root visits and every tape span is bounded by $2t+O(1)$. The two machines take identical exterior segments under relabeling. For each matching command the variable padding traversals on both sides have equal lengths, and all remaining addressed window legs have a fixed finite maximum. The other history therefore has at most a fixed multiple of $t+1$ steps and admits an elementary flat encoding. Bounded induction on the supplied visits verifies the match. The proof is symmetric and uses no evaluation of a universal proof predicate.

## Numerical independence

Take $T$ in the upstream convention. For the usual independence proof the two inherited inputs are a conversion in EFA from a supplied old halting history to an ordinary $T$-refutation, and a fixed proof in $T$ of $\neg H_{339}\to\mathrm{Con}(T)$. The new simulation composes with the former and is available inside $T$ for the latter. Thus the same two inputs apply at 337. Under $\mathrm{Con}(T)$, EFA rules out an actual halt. For each numeral $b$ the continuing prefix through $b$ can then be printed as a $T$-proof using elementary bounds. Combining a proposed proof of $\mathrm{BB}(337)=\dot b$ with that prefix gives a proof of $\neg H_{337}$ and hence of $\mathrm{Con}(T)$ in $T$, contradicting the formalized second incompleteness argument. The new simulation transfers those machine-specific inputs. A numerical bound for 339 in isolation would not justify the lowering. The logical calibration and the weak-theory printers of the original are dependencies rather than claims established by the finite checker.

AI-assisted optimization and written argument. No proof-assistant or independent human certification is claimed. Source credit to maxilism, including the [CC BY 4.0 terms](https://creativecommons.org/licenses/by/4.0/). The table and certificate are modified derivatives. No endorsement is implied.

The [paper proof for the predecessor](../contextual-287-336-339.md#339) supplies both inherited inputs, including elementary extraction from a supplied halting history and the fixed implication in the object theory. The simulation above composes with those two transformations separately.
