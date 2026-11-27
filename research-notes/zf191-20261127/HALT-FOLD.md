# The fold of state 165 into state 151

In the published 192-state table, replace each destination 165 with 151 and delete the pair of rows at 165. Compact the labels in increasing order, including halt. This gives 191 working states.

Old states 151 and 165 both take the transition (1,L,156) on input 1. State 151 on 0 takes (0,L,155). State 165 on 0 enters halt. Thus the folded run follows the original exactly through relabeled states up to the original first use of 165 on 0. The 44,181-step blank initialization and 7,717 of the 7,718 finite window contracts survive. The remaining contract is the halt site, number 10.

The sole remaining edge into halt is the transition at state 0 reading 1. There is no incoming edge to 0. The first step of the blank run reads 0 and enters 1. Induction on run length proves in ZF that the folded machine runs forever. Under consistency of ZF, Gödel's second incompleteness theorem therefore excludes a ZF proof that this table's nonhalting is equivalent to Con(ZF).

One repair experiment allowed a row on the failed halt path to move into state 0 with either write and either direction. Reading 1 there now ends the repaired computation. For the 165-into-151 fold, fifteen row changes made the single halt case pass in a confined 400-step test. Each broke an ordinary decoder case. I also tested this repair pattern and one further decoder-row change for the three choices of merged rows which pass every ordinary case. Screening at most 180 steps per case and omitting protected engine controls, 250,128 further transition choices gave no full survivor. These bounds leave open changes to more rows or to the address layout.
