module
public import M6.TreeSite
public import Q218.SourceSite28

/-!
Exact Q218 source as 176 shared internal nodes and 23 distinct leaf opcodes.
The tree expands to the pinned 4702-entry source.sites.json:
70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd.

The generic M6 tree lookup and resolver theorems connect the shared tree to
its complete source array. Only the already checked site28 is connected to
literal execution here. This module does not assert global runtime coverage.
-/

@[expose] public section
namespace Q218.Program
open M6.Source M6.Source.PathTrie

def node0 : Tree := .node (.leaf (.dec 6)) (.leaf (.continueTo 2))
def node1 : Tree := .node node0 (.leaf (.breakTo 1))
def node2 : Tree := .node (.leaf (.dec 5)) node1
def node3 : Tree := .node node2 (.leaf (.dec 6))
def node4 : Tree := .node (.leaf (.dec 5)) (.leaf (.continueTo 1))
def node5 : Tree := .node node4 node1
def node6 : Tree := .node node3 node5
def node7 : Tree := .node node6 (.leaf (.halt))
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
def node110 : Tree := .node node86 node102
def node111 : Tree := .node node109 node110
def node112 : Tree := .node node53 node111
def node113 : Tree := .node (.leaf (.inc 1)) node78
def node114 : Tree := .node (.leaf (.inc 1)) node59
def node115 : Tree := .node node64 node114
def node116 : Tree := .node node58 node115
def node117 : Tree := .node node53 node116
def node118 : Tree := .node node115 node64
def node119 : Tree := .node node53 node118
def node120 : Tree := .node node58 node119
def node121 : Tree := .node node95 node65
def node122 : Tree := .node node95 node116
def node123 : Tree := .node node121 node122
def node124 : Tree := .node node53 node123
def node125 : Tree := .node node64 node117
def node126 : Tree := .node node125 node121
def node127 : Tree := .node node126 node126
def node128 : Tree := .node node124 node127
def node129 : Tree := .node node128 node124
def node130 : Tree := .node node120 node129
def node131 : Tree := .node node79 node84
def node132 : Tree := .node node64 node84
def node133 : Tree := .node node84 node53
def node134 : Tree := .node node133 node116
def node135 : Tree := .node node66 node134
def node136 : Tree := .node node95 node135
def node137 : Tree := .node node136 node135
def node138 : Tree := .node node132 node137
def node139 : Tree := .node node117 node96
def node140 : Tree := .node node84 node131
def node141 : Tree := .node node93 node140
def node142 : Tree := .node node95 node141
def node143 : Tree := .node node139 node142
def node144 : Tree := .node node138 node143
def node145 : Tree := .node node131 node144
def node146 : Tree := .node node130 node145
def node147 : Tree := .node node117 node146
def node148 : Tree := .node node79 node147
def node149 : Tree := .node node92 node148
def node150 : Tree := .node node113 node149
def node151 : Tree := .node node112 node150
def node152 : Tree := .node node69 node151
def node153 : Tree := .node (.leaf (.dec 3)) node40
def node154 : Tree := .node node152 node153
def node155 : Tree := .node (.leaf (.dec 1)) (.leaf (.continueTo 1))
def node156 : Tree := .node node6 node155
def node157 : Tree := .node (.leaf (.dec 4)) node18
def node158 : Tree := .node node10 node157
def node159 : Tree := .node node158 node156
def node160 : Tree := .node node156 node159
def node161 : Tree := .node node160 (.leaf (.breakTo 1))
def node162 : Tree := .node node154 node161
def node163 : Tree := .node node68 node162
def node164 : Tree := .node (.leaf (.dec 3)) node163
def node165 : Tree := .node node72 node37
def node166 : Tree := .node node6 node58
def node167 : Tree := .node node165 node166
def node168 : Tree := .node node164 node167
def node169 : Tree := .node node168 (.leaf (.continueTo 3))
def node170 : Tree := .node (.leaf (.dec 3)) node169
def node171 : Tree := .node node37 node52
def node172 : Tree := .node node170 node171
def node173 : Tree := .node node36 node172
def node174 : Tree := .node node173 node23
def node175 : Tree := .node node21 node174

/-- The exact source tree, sharing repeated subtrees definitionally. -/
def trie : Tree := node175

/-- Complete source-array semantics; no site is removed by DAG sharing. -/
def sites : Array Site := (flatten trie).toArray

theorem flatten_exact : flatten trie = sites.toList := by simp [sites]

theorem trie_count : size trie = 4702 := by decide +kernel

theorem sites_count : sites.size = 4702 := by
  simpa only [sites, List.size_toArray, length_flatten] using trie_count

/-- Exact path of a valid source ordinal; invalid ordinals have no default path. -/
def path (i : Fin 4702) : Path :=
  (sites[i.val]'(by simpa only [sites_count] using i.isLt)).path

/-- The fast tree-based lookup is exactly source-array lookup. -/
theorem nth_site (i : Nat) : nthSite trie i = sites[i]? := by
  simpa only [sites, List.getElem?_toArray] using nthSite_eq trie i

/-- Valid-index path lookup is characterized by the fast Option-valued lookup. -/
theorem path_lookup (i : Fin 4702) :
    (nthSite trie i.val).map (fun s => s.path) = some (path i) := by
  rw [nth_site, Array.getElem?_eq_getElem
    (by simpa only [sites_count] using i.isLt)]
  rfl

/-- The fast resolver has the same meaning as the complete source array. -/
theorem resolve_tree (i : Nat) :
    resolveAt sites i = (nthSite trie i).bind (M6.FastResolve.resolveTree trie) := by
  rw [nth_site]
  unfold resolveAt
  rw [show M6.FastResolve.resolveTree trie = resolve sites from
    funext (M6.FastResolve.resolveTree_eq trie sites flatten_exact)]
  rfl

theorem nth_site28 :
    nthSite trie 28 = some ⟨Q218.SourceSite28.sourcePath, .inc 8⟩ := by
  decide +kernel

theorem nth_site29 :
    nthSite trie 29 = some ⟨Q218.SourceSite28.targetPath, .inc 6⟩ := by
  decide +kernel

theorem path28 : path 28 = Q218.SourceSite28.sourcePath := by
  apply Option.some.inj
  calc
    some (path 28) = (nthSite trie 28).map (fun s => s.path) := (path_lookup 28).symm
    _ = some Q218.SourceSite28.sourcePath := by rw [nth_site28]; rfl

theorem path29 : path 29 = Q218.SourceSite28.targetPath := by
  apply Option.some.inj
  calc
    some (path 29) = (nthSite trie 29).map (fun s => s.path) := (path_lookup 29).symm
    _ = some Q218.SourceSite28.targetPath := by rw [nth_site29]; rfl

/-- Source-array resolution, including the exact successor ordinal. -/
theorem resolved28 : resolveAt sites 28 = some (.inc 8 (some 29)) := by
  rw [resolve_tree]
  decide +kernel

/-- The accepted local effect is the actual step of the complete source. -/
theorem source_step28 (vs : List Nat) (hv : 10 <= vs.length) :
    step sites ⟨.at 28, readFile vs⟩ =
      ⟨.at 29, readFile (M6.Runtime.incr 1 vs ++ [1])⟩ := by
  rw [step_of_resolved resolved28]
  exact Q218.SourceSite28.source_effect vs hv

/-- The matching literal run uses paths looked up in the complete source. -/
theorem literal_step28 (n : Nat) (vs : List Nat) (hv : 10 <= vs.length) :
    M6.Zip.Reach1 Q218.Table.machine
      (M6.Runtime.conc n vs (Q218.RuntimeContracts.rootFrame (path 28)))
      (M6.Runtime.conc n (M6.Runtime.incr 1 vs ++ [1])
        (Q218.RuntimeContracts.rootFrame (path 29))) := by
  rw [path28, path29]
  exact Q218.SourceSite28.literal_reach n vs hv

end Q218.Program
