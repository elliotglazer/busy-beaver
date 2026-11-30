# How the 325-state table was found and checked

A decoder-layout change and a SAT fold produced the 325-state table for the 529-operation marker-2 Reinhardt gate. The winning assignment reconstructs the exact table, SHA-256 `a1f89754cc5442a7fbf7cf5a5b4a76a1f3c3ed0c5cee3d8ad12ec334994f6a17`. These checks establish the physical implementation of the gate. The calibration of that gate to ordinary consistency has a separate paper proof. [Transition table](../machine.tm)

## Reproduction

From this directory, run both commands. Python 3.10 or newer suffices. Neither command needs a SAT solver.

```sh
python -I -B check.py --mutation-test
python -I -B ../physical.py --mutation-test
```

The first command reconstructs the quotient from the SAT assignment and the archived raw transitions. The second reconstructs the source control graph, executes the physical windows, and checks both inputs to every unbounded register control. The checker uses the donor files in the same repository. [Fold checker](check.py) · [Physical checker](../physical.py) · [ZF192 donor](../../zf192/)

## Decoder layout and SAT run

The copied source is `modal4_closedvac_j3_mark2_q1_perm1`. The canonical compact-JSON gate hash is `20f2233adcf8af3b5384a4fc89607d57e05f8292ed98c44df3296e3c6311f464` and its emitted word hash is `31410db6bcb3234ac24a4d15f53a68bc6ff584660386e797a92c5fe4b00e9274`. Grammar seed 99 produced six decoder trees with a shared-subtree score of 139. Reading the leaves from left to right gives the first 525 operations. Four donor operations supply the suffix. The checker expands the forest and matches all 525 leaf placements to the physical certificate. [Decoder forest](forest.json) · [Source and raw transitions](../source-and-covered.json) · [Physical certificate](../physical-certificate.json)

A preliminary quotient used 326 states. The winning SAT run used trial 0, random seed 7642 and a release fraction of 1, allowing all 345 raw states to be reassigned. A pair of states is eligible for identification when all their jointly specified bit transitions agree on write and direction and their respective target states can also be identified. Iterating this condition removed incompatible pairs until 149 eligible pairs remained. The CNF includes successor-closure and transitivity clauses and auxiliary variables requiring at least 20 state eliminations. Its 883 variables occur in 3,062 clauses. The model selects 25 pair relations. Their connected components give precisely the recorded 325-state partition with start state 0. The checker verifies each clause, independently reconstructs the 149 eligible pairs, and uses the selected pairs to compute the state map. It then evaluates every prescribed raw transition to reconstruct the literal table. [Winning formula](winning.cnf) · [Satisfying assignment](winning.model) · [Previous and local maps](fold-images.json) · [Final quotient](../quotient.json)

The origin audit reproduced the winning run using CPython 3.12.14 and CaDiCaL 2.1.2 on Windows. The solver executable had SHA-256 `04a8b8f26d1a329856dc6ba67174a33aab688f3478c9f43215c16264ebb9f7f0`. To rerun SAT, use `cadical -q -c 120000 winning.cnf`. The archived run returned 10. The LF-encoded CNF hash is `f490124d2963db8bbc4a6b9333604214866cb20f0204be509d7d452706cd51df`. The same CNF used CRLF in the original run, yielding `d2beee7d4fb7f9a53e4056bb4ba5afbd0fa30949cc854966b88def71bc3b184a`. The archived model's LF-encoded hash is `abf9c97744fc974301e999fef3557b24bd830f04b81aad374a8983020b012083`. This is a positive 325-state witness. Minimality remains open.

## Independent checks and negative controls

Independent origin replay regenerated all 667 raw arms, the 345-state raw domain, every source address/opcode/successor and the same SAT map and table. The separate physical replay counts 6,343 addresses, 14,430 windows of at most 142 steps, 44,269 blank startup steps, and both bit arms for each of 29 register controls. The covered source obligations constrain 649 of the table's 650 physical arms. State 109 reading 0 supplies the sole default transition. [Physical receipt](../receipt.json)

The portable mutation test rejected 1,947 altered transition fields, one write flip, direction reversal and destination change on each of the 649 covered arms. Changing the default write at (109, 0) preserved the congruence and changed the table's hash. Removing an identification needed for the published partition also failed the reconstruction.

In the origin audit I also deleted raw arm (164, 0), whose physical image is constrained by another raw arm. Comparing with regenerated coverage detected the deletion. Finally I made the first step halt immediately, rewrote the submitted raw rows to agree, and rehashed the malicious table. Comparing the forged table only with the forged rows accepted it. Regenerating the raw graph and independently running the physical boot each rejected it.

