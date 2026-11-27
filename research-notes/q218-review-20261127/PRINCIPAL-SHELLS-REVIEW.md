# Independent principal-shell completion review

27 November 2026. Additive review. Earlier snapshots are unchanged.

Reviewed source pins:

- ../q218-interface-20261127/principal_shells.py: daef51b1ed9972533f4a9e7af25afda03fed860d862dc83785425b2dcdaaafc0.
- ../q218-interface-20261127/PRINCIPAL-UNIVERSAL-COMPLETION.md: 17a35c298560e9e241f4df59c6f4c2fbc9878416871374e83ec444f1001c0cb9.
- ../q218-interface-20261127/principal_shell_checks.py: acab6b291a26222d8218c0ec06ba32fe7f65aadc7369436b6ee874d846a5ebda.

## Accepted supplied-domain result

The code validates its canonical acyclic dictionary, freezes the original nodes, and requires selected principal nodes to be typed universal formulas. For labels below M it generates exactly 1+2M+2M^2 shallow terms: zero, variables, successors, sums and products.

It adds prospective V and QK heads and GEN body/conclusion pairs for the supplied principals. It computes capture-tested substitution targets for each applicable principal and shallow term. Memoization runs over the frozen acyclic graph. Newly generated targets are not recursively promoted to new principals.

V heads are candidates only. The original NF rule still has to establish their side condition. UI heads likewise require actual SF derivations. The completion does not turn every proposed head into an axiom.

For S supplied shells, K frozen nodes and T shallow terms, a conservative work and node bound is O(S*K*T), plus fixed theory heads and finite overhead. The source keeps numerical labels and syntax roles distinct.

Combined with the independently reviewed shallow-UI normal form, the principal nodes occurring in a supplied normalized proof suffice to recover its actual nonpropositional heads and GEN boundaries. This is a theorem about a supplied corpus. It does not say a unary-generated dictionary contains those principals.

## Independent executable checks

The portable checker check_principal_shells_independent.py uses a separate recursive free-for/substitution calculation, independently constructed ASTs and original SF/NF checks. The saved receipt principal-shells-independent.json records:

- 522 legal UI instances checked.
- 36 capturing instances rejected.
- 54 NF side-condition cases checked.
- 7 malformed or cyclic inputs rejected.
- Stocks for M=0,1,3 had exactly1,5,25 terms.
- Actual GEN pairs, QK candidates and all13 fixed theory heads matched.

The checker explicitly avoids creating a node while testing whether the completed dictionary already contains it. These finite tests support the source audit; they are not a B formalization or a proof of arbitrary unary coverage.

## Remaining boundary

Global label compaction and the shallow annotation stock are polynomial in a supplied proof's length. Arbitrary quantified formula bodies remain dependent on that proof. No theorem currently supplies all required principal shells from unary length alone within a polynomial phase. The completed finite domain therefore yields no replacement state count or B-qualified blank machine.
