Complete Tarski-Bernays replacement, 2026-11-12

Replace only dominated rho8 by three classical implication schemas:
  K(A,B)=A->(B->A).
  Syll(A,B,C)=(A->B)->((B->C)->(A->C)).
  Peirce(A,U)=((A->U)->A)->A.
All modal rows, equality-vacuity bundle, exact safe K seed, MP and closed GEN remain unchanged.

This is a known complete basis for the classical implicational fragment, not a proposed weaker basis. Primary reference: Wernhard and Bibel, Investigations into Proof Structures, Journal of Automated Reasoning68,24(2024), Section2.2, https://doi.org/10.1007/s10817-024-09711-8. The unchanged rho6 supplies explosion as in the existing calibration, so the falsity interface is retained. A finite numeric calibration certificate was not generated because source cost already loses substantially.

The original source reads U with U<=B. Its partial rho8 value is((A->U)->B). Change only the copied B after its read to A, giving the Peirce antecedent; append A and I to finish Peirce. Every pair(A,U) occurs by choosing B>=U. K and Syll use independent A,B,C; every triple occurs with U=0. Hence all three unrestricted schemas are enumerated. The selector stack contains two additional formula roots but retains the same self-delimiting push/pop mechanism and input schedule.

Twelve full source layouts were checked: six simultaneous variable permutations of K/Syll, both emission orders. Source AST parses exactly as Peirce,K,Syll;4125 untouched instructions preserve exact mapped CFG. Best208 DAG,4627 instructions,depth39,zero6. Current accepted source has196 DAG,4363 instructions. Therefore no literal allocation was attempted. This was distinct from earlier K/S+QI proposals and gave no optimization.

Complete source recipes, pins, hashes and per-layout costs are in price.py and result.json.
