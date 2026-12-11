# Direct numerical claim and proof obligations

Use deterministic two-way binary tape machines. Start at coordinate zero in working state zero with every tape cell zero. Each line of a table gives current state, scanned bit, written bit, direction and destination. All moves are one cell. For size n, working states run from 0 through n−1 and the separate terminal is n. Count the move entering it. For each standard n and b let U(n,b) say that every halting run of an n-state table from blank has length at most b. Use ordinary PA codes for tables and finite histories or a formulation PA proves equivalent.

In classical ZFC under syntactic Con(PA), for every standard n at least 141 and standard b the proposal is that PA has no proof of U(n,b). This rules out a proved numeral value. It does not address existential assertions of a bound, two-sided independence or optimality.

For the direct table, syntactic consistency implies actual divergence. A PA proof of divergence would imply the ordinary PA consistency sentence by the internal transformation from a PA refutation to a halt, contradicting the second incompleteness theorem.

For each fixed larger size, redirect the terminal to the new terminal and add legal unreachable rows. PA induction proves agreement of finite histories up to the halt move. PA verifies each actual continuing prefix of fixed length, including length zero. A proof of U(n,b) specialized to the padded machine, together with the prefix of length b and determinism, would prove divergence.

## Earlier arguments

See [the proof-code appendices](predecessor/README.md). Retain the unary file proof, stride-three constructors, single-comparison gate proof, positive modal derivation, masked selection and representative construction, arithmetic interpretation and internal proof transformations including the correction for variable conclusions. DIRECT.md replaces the startup, program, command compiler and enumeration argument. Its proof of the converse requires arbitrary PA derivations with unrestricted induction, full freshening and substitution, and the ordinary proof-predicate comparison. No finite cutoff on source depth suffices.

For the ordinary predicate and proof emitters use the PA184 PRA paper version 3.0 in Elliot Glazer’s Busy Beaver repository at revision 0df5cbb4fed7458515137443e739ed7ef389a873, source SHA-256 e9a34167822e483b654d4e9a9f955456a9d47817ae5319e3fe66cb993a753383. Use the inventory anchors to James Chang’s BusyBeaver project at 88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc and its Foundation dependencies.

## Credit and scope

AI model attribution for this round — GPT-6.3-Astra. The direct construction builds on the earlier joint PA team’s register compiler, logical rules, single-comparison argument and syntax translation. Reviews described here are by AI readers. There is no recorded end-to-end human audit or new proof-assistant certification of the 141-state theorem.

Credit James Chang for the ZF192 register protocol and machine lineage, H. Hernan Moraldo and Google DeepMind’s Cryptids project for the 173-state construction, contextual control and formal templates, and the PA184 authors for the arithmetic proof interface. The relevant Cryptids revision is ab67d842db2f8a93efec9419fcdcb9ed19f495df, and the earlier Chang machine revision is bd3f7575b2277addb6c043201b0404d6016564be. Retain Jan Łukasiewicz’s single axiom and Christoph Wernhard and Wolfgang Bibel’s condensed-detachment derivation in *Investigations into Proof Structures*.

The table, control graph, scheduling, formula program and finite checkers are modified constructions. The accompanying MIT and Apache notices concern their covered antecedents. No upstream endorsement or blanket relicensing is implied.
