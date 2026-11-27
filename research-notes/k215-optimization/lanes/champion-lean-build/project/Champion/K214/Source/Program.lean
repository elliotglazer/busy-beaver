module
public import M6.TreeSite

/-!
The complete accepted K214 source tree. Its 4363 ordered leaves are exactly the
pinned pa-round2-0-0-h5swap.json rows. Shared branch definitions compress repeated
subtrees; neither source paths nor operations are omitted or replaced.
-/

@[expose] public section
namespace K214.Source.Program
open M6.Source M6.Source.PathTrie

def node0 : Tree := .node (.leaf (.dec 6)) (.leaf (.continueTo 2))
def node1 : Tree := .node node0 (.leaf (.breakTo 1))
def node2 : Tree := .node (.leaf (.dec 5)) node1
def node3 : Tree := .node node2 (.leaf (.dec 6))
def node4 : Tree := .node (.leaf (.dec 5)) (.leaf (.continueTo 1))
def node5 : Tree := .node node4 node1
def node6 : Tree := .node node3 node5
def node7 : Tree := .node node6 (.leaf .halt)
def node8 : Tree := .node (.leaf (.dec 6)) (.leaf (.breakTo 1))
def node9 : Tree := .node (.leaf (.inc 6)) (.leaf (.continueTo 2))
def node10 : Tree := .node (.leaf (.dec 7)) node9
def node11 : Tree := .node node8 node10
def node12 : Tree := .node node11 (.leaf (.continueTo 3))
def node13 : Tree := .node (.leaf (.inc 7)) node12
def node14 : Tree := .node (.leaf (.dec 2)) node13
def node15 : Tree := .node (.leaf (.inc 2)) (.leaf (.continueTo 2))
def node16 : Tree := .node (.leaf (.dec 7)) node15
def node17 : Tree := .node node14 node16
def node18 : Tree := .node (.leaf (.inc 5)) (.leaf (.continueTo 2))
def node19 : Tree := .node (.leaf (.dec 6)) node18
def node20 : Tree := .node node17 node19
def node21 : Tree := .node node7 node20
def node22 : Tree := .node (.leaf (.dec 8)) (.leaf (.breakTo 1))
def node23 : Tree := .node (.leaf (.inc 6)) (.leaf (.continueTo 3))
def node24 : Tree := .node (.leaf (.inc 8)) node23
def node25 : Tree := .node (.leaf (.dec 0)) node24
def node26 : Tree := .node (.leaf (.inc 0)) node0
def node27 : Tree := .node node25 node26
def node28 : Tree := .node node22 node27
def node29 : Tree := .node (.leaf (.dec 8)) node13
def node30 : Tree := .node (.leaf (.inc 8)) (.leaf (.continueTo 2))
def node31 : Tree := .node (.leaf (.dec 7)) node30
def node32 : Tree := .node node29 node31
def node33 : Tree := .node (.leaf (.inc 3)) (.leaf (.continueTo 2))
def node34 : Tree := .node (.leaf (.dec 6)) node33
def node35 : Tree := .node node32 node34
def node36 : Tree := .node node28 node35
def node37 : Tree := .node (.leaf (.dec 1)) node9
def node38 : Tree := .node (.leaf (.inc 1)) (.leaf (.continueTo 2))
def node39 : Tree := .node (.leaf (.dec 2)) node38
def node40 : Tree := .node (.leaf (.inc 7)) node23
def node41 : Tree := .node (.leaf (.dec 1)) node40
def node42 : Tree := .node (.leaf (.dec 6)) node38
def node43 : Tree := .node (.leaf (.inc 7)) node42
def node44 : Tree := .node node43 (.leaf (.continueTo 3))
def node45 : Tree := .node (.leaf (.dec 6)) node44
def node46 : Tree := .node node41 node45
def node47 : Tree := .node node46 node16
def node48 : Tree := .node node39 node47
def node49 : Tree := .node node37 node48
def node50 : Tree := .node (.leaf (.inc 1)) node23
def node51 : Tree := .node (.leaf (.dec 5)) node50
def node52 : Tree := .node node51 node19
def node53 : Tree := .node node49 node52
def node54 : Tree := .node (.leaf (.dec 4)) node50
def node55 : Tree := .node (.leaf (.inc 4)) (.leaf (.continueTo 2))
def node56 : Tree := .node (.leaf (.dec 6)) node55
def node57 : Tree := .node node54 node56
def node58 : Tree := .node node49 node57
def node59 : Tree := .node (.leaf (.inc 1)) (.leaf (.inc 1))
def node60 : Tree := .node node59 node59
def node61 : Tree := .node node60 (.leaf (.continueTo 2))
def node62 : Tree := .node (.leaf (.dec 7)) node61
def node63 : Tree := .node node46 node62
def node64 : Tree := .node node17 node63
def node65 : Tree := .node node64 (.leaf (.inc 1))
def node66 : Tree := .node node65 (.leaf (.inc 1))
def node67 : Tree := .node node58 node66
def node68 : Tree := .node node53 node67
def node69 : Tree := .node node32 node19
def node70 : Tree := .node node56 node58
def node71 : Tree := .node node32 node70
def node72 : Tree := .node node71 node64
def node73 : Tree := .node node53 node64
def node74 : Tree := .node node58 node73
def node75 : Tree := .node (.leaf (.dec 3)) node50
def node76 : Tree := .node node75 node34
def node77 : Tree := .node node49 node76
def node78 : Tree := .node node77 node73
def node79 : Tree := .node node64 node64
def node80 : Tree := .node node79 node68
def node81 : Tree := .node node78 node80
def node82 : Tree := .node node74 node81
def node83 : Tree := .node (.leaf (.inc 1)) node64
def node84 : Tree := .node node49 node83
def node85 : Tree := .node node84 node67
def node86 : Tree := .node node85 node84
def node87 : Tree := .node node86 node73
def node88 : Tree := .node node82 node87
def node89 : Tree := .node node72 node88
def node90 : Tree := .node node77 node66
def node91 : Tree := .node node53 node90
def node92 : Tree := .node node67 node68
def node93 : Tree := .node node90 node64
def node94 : Tree := .node node58 node65
def node95 : Tree := .node node53 node94
def node96 : Tree := .node node93 node95
def node97 : Tree := .node node92 node96
def node98 : Tree := .node node91 node97
def node99 : Tree := .node node89 node98
def node100 : Tree := .node node64 node99
def node101 : Tree := .node node100 node91
def node102 : Tree := .node node77 node94
def node103 : Tree := .node (.leaf (.inc 1)) node102
def node104 : Tree := .node node80 (.leaf (.inc 1))
def node105 : Tree := .node node103 node104
def node106 : Tree := .node node78 node105
def node107 : Tree := .node node105 node106
def node108 : Tree := .node node101 node107
def node109 : Tree := .node node58 node108
def node110 : Tree := .node node53 node66
def node111 : Tree := .node node84 node110
def node112 : Tree := .node node111 node84
def node113 : Tree := .node node112 node102
def node114 : Tree := .node node109 node113
def node115 : Tree := .node node53 node114
def node116 : Tree := .node (.leaf (.inc 1)) node78
def node117 : Tree := .node node92 node104
def node118 : Tree := .node node116 node117
def node119 : Tree := .node node118 node68
def node120 : Tree := .node (.leaf (.inc 1)) node96
def node121 : Tree := .node node120 node95
def node122 : Tree := .node node119 node121
def node123 : Tree := .node node77 node65
def node124 : Tree := .node node58 node123
def node125 : Tree := .node node64 node90
def node126 : Tree := .node node124 node125
def node127 : Tree := .node node123 node126
def node128 : Tree := .node node53 node127
def node129 : Tree := .node node64 node67
def node130 : Tree := .node node77 node129
def node131 : Tree := .node node130 node130
def node132 : Tree := .node node102 node131
def node133 : Tree := .node node64 node110
def node134 : Tree := .node node133 node77
def node135 : Tree := .node node133 node84
def node136 : Tree := .node node134 node135
def node137 : Tree := .node node132 node136
def node138 : Tree := .node node128 node137
def node139 : Tree := .node node129 node132
def node140 : Tree := .node node138 node139
def node141 : Tree := .node node102 node140
def node142 : Tree := .node node84 node125
def node143 : Tree := .node node141 node142
def node144 : Tree := .node node93 node143
def node145 : Tree := .node node122 node144
def node146 : Tree := .node node115 node145
def node147 : Tree := .node node69 node146
def node148 : Tree := .node (.leaf (.dec 3)) node40
def node149 : Tree := .node node84 node148
def node150 : Tree := .node node79 node149
def node151 : Tree := .node node147 node150
def node152 : Tree := .node (.leaf (.dec 1)) (.leaf (.continueTo 1))
def node153 : Tree := .node node6 node152
def node154 : Tree := .node (.leaf (.dec 4)) node18
def node155 : Tree := .node node10 node154
def node156 : Tree := .node node155 node153
def node157 : Tree := .node node153 node156
def node158 : Tree := .node node157 (.leaf (.breakTo 1))
def node159 : Tree := .node node151 node158
def node160 : Tree := .node node68 node159
def node161 : Tree := .node (.leaf (.dec 3)) node160
def node162 : Tree := .node node72 node37
def node163 : Tree := .node node6 node58
def node164 : Tree := .node node162 node163
def node165 : Tree := .node node161 node164
def node166 : Tree := .node node165 (.leaf (.continueTo 3))
def node167 : Tree := .node (.leaf (.dec 3)) node166
def node168 : Tree := .node node37 node52
def node169 : Tree := .node node167 node168
def node170 : Tree := .node node36 node169
def node171 : Tree := .node node170 node23
def node172 : Tree := .node node21 node171

/-- The entire accepted source, including startup, AX, MP and the scheduler. -/
def trie : Tree := node172

/-- Ordered source instructions on their full finite carrier. -/
def sites : Array Site := (flatten trie).toArray

theorem flatten_exact : flatten trie = sites.toList := by
  simp only [sites, List.toList_toArray]

theorem sites_count : sites.size = 4363 := by
  rw [sites, List.size_toArray, length_flatten]
  decide +kernel

theorem nthSite_sites (i : Nat) : nthSite trie i = sites[i]? := by
  simpa only [sites, List.getElem?_toArray] using nthSite_eq trie i

/-- Fast tree lookup has the exact source-array jump semantics. -/
theorem resolve_tree (i : Nat) :
    resolveAt sites i = (nthSite trie i).bind (M6.FastResolve.resolveTree trie) := by
  rw [nthSite_sites]
  unfold resolveAt
  rw [show M6.FastResolve.resolveTree trie = resolve sites from
    funext (M6.FastResolve.resolveTree_eq trie sites flatten_exact)]
  rfl

end K214.Source.Program
