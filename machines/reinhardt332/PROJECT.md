# R332 release scope

Version 1.0. The release identifies one blank-tape, two-symbol, two-way deterministic Turing machine by the SHA-256 of machine.tm. It has 332 working states numbered 0 through 331 and halts upon entering state 332. The time is the number of transitions through that entry. The target theory is ordinary choiceless ZF with a named nonidentity pure-elementary embedding of the universe into itself and full expanded Separation and Collection. Proofs may use cuts. We write ZFR for the presentation in the paper.

The primary claims are the halting/ordinary-inconsistency equivalence and the uniform exclusion, over EFA plus ordinary Con(ZFR), of ZFR proofs assigning a specific numeral to BB(332). The internal proof requirements of these two assertions are recorded separately. The verification is a paper argument with executable source and implementation checks. The donor's formalization proves claims about Chang's machine and serves as a source for the adapted argument.

The release includes its independent reviews, adversarial examples, executable checks, source terms, dense table, physical certificate and checksum manifest. Its destination is elliotglazer/busy-beaver, version tag reinhardt332-v1.0. [Protocol A, edition 2](https://github.com/elliotglazer/protocols/blob/9d4be56ed4955ad66a82db6ed1acdbaf4f4144cb/Protocol_A.md)
