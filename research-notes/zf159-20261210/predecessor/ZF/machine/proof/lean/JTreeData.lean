/- Modified for this ZF construction. See ../CREDITS.md from the project root. -/
/-
Copyright (c) 2026 James Chang
Copyright 2026 Google LLC

Use of this source code is governed by an MIT-style
license that can be found in the LICENSE file or at
https://opensource.org/licenses/MIT.

SPDX-License-Identifier: MIT

Modified in place from `ZF192/Support/ZF192Support/Machine/RegisterProgram/TreeData.lean` in James
Chang's MIT-licensed `ZF192`
(`https://github.com/jamesyc/BusyBeaver`, commit
`bd3f7575b2277addb6c043201b0404d6016564be`).
See `third_party/jamesyc_busybeaver/LICENSE` and `README.md`.
-/
module

public import Cryptids.Zf173.Core.RMDefs
public import ZfThirdParty.Tree

/-!
# Concrete `zf_173` Binary-Tree Program DAG Data (`ZfThirdParty.TreeData`)

Replaced in place from James Chang's `ZF192` `TreeData.lean`. Note: `jdagNd_0..13` retain
the 11-leaf `SHIFT` halt-test gadget structure inherited from `ZF192` (`EQ7` architecture),
while `jdagNd_14..177` encode Google's 5-axiom `C_NEQ + G_B2` proof enumerator for `zf_173`.
-/

@[expose] public section

namespace ZfcIndependentTm.VMCorrectness

open ZfcIndependentTm

abbrev jrecordNumRegs : ℕ := 9

def jdagNd_0 : DAGTree jrecordNumRegs := .leaf (.dec ⟨5, by decide⟩)
def jdagNd_1 : DAGTree jrecordNumRegs := .leaf (.dec ⟨6, by decide⟩)
def jdagNd_2 : DAGTree jrecordNumRegs := .leaf (.continueTo 2)
def jdagNd_3 : DAGTree jrecordNumRegs := .node 2 jdagNd_1 jdagNd_2
def jdagNd_4 : DAGTree jrecordNumRegs := .leaf (.breakTo 1)
def jdagNd_5 : DAGTree jrecordNumRegs := .node 3 jdagNd_3 jdagNd_4
def jdagNd_6 : DAGTree jrecordNumRegs := .node 4 jdagNd_0 jdagNd_5
def jdagNd_7 : DAGTree jrecordNumRegs := .node 5 jdagNd_6 jdagNd_1
def jdagNd_8 : DAGTree jrecordNumRegs := .leaf (.continueTo 1)
def jdagNd_9 : DAGTree jrecordNumRegs := .node 2 jdagNd_0 jdagNd_8
def jdagNd_179 : DAGTree jrecordNumRegs := .leaf (.clrDec ⟨6, by decide⟩)
def jdagNd_180 : DAGTree jrecordNumRegs := .leaf (.clrDec ⟨5, by decide⟩)
def jdagNd_181 : DAGTree jrecordNumRegs := .node 2 jdagNd_180 jdagNd_4
def jdagNd_10 : DAGTree jrecordNumRegs := .node 3 jdagNd_179 jdagNd_181
def jdagNd_11 : DAGTree jrecordNumRegs := .node 8 jdagNd_7 jdagNd_10
def jdagNd_12 : DAGTree jrecordNumRegs := .leaf .halt
def jdagNd_13 : DAGTree jrecordNumRegs := .node 9 jdagNd_11 jdagNd_12
def jdagNd_14 : DAGTree jrecordNumRegs := .leaf (.dec ⟨2, by decide⟩)
def jdagNd_15 : DAGTree jrecordNumRegs := .leaf (.incContinue ⟨7, by decide⟩ 2)
def jdagNd_16 : DAGTree jrecordNumRegs := .node 2 jdagNd_1 jdagNd_15
def jdagNd_17 : DAGTree jrecordNumRegs := .leaf (.dec ⟨7, by decide⟩)
def jdagNd_18 : DAGTree jrecordNumRegs := .leaf (.incContinue ⟨6, by decide⟩ 1)
def jdagNd_19 : DAGTree jrecordNumRegs := .node 2 jdagNd_17 jdagNd_18
def jdagNd_20 : DAGTree jrecordNumRegs := .node 4 jdagNd_16 jdagNd_19
def jdagNd_21 : DAGTree jrecordNumRegs := .leaf (.incContinue ⟨6, by decide⟩ 2)
def jdagNd_22 : DAGTree jrecordNumRegs := .node 5 jdagNd_20 jdagNd_21
def jdagNd_23 : DAGTree jrecordNumRegs := .node 6 jdagNd_14 jdagNd_22
def jdagNd_24 : DAGTree jrecordNumRegs := .leaf (.incContinue ⟨2, by decide⟩ 1)
def jdagNd_25 : DAGTree jrecordNumRegs := .node 2 jdagNd_17 jdagNd_24
def jdagNd_26 : DAGTree jrecordNumRegs := .node 8 jdagNd_23 jdagNd_25
def jdagNd_27 : DAGTree jrecordNumRegs := .leaf (.incContinue ⟨5, by decide⟩ 1)
def jdagNd_28 : DAGTree jrecordNumRegs := .node 2 jdagNd_1 jdagNd_27
def jdagNd_29 : DAGTree jrecordNumRegs := .node 10 jdagNd_26 jdagNd_28
def jdagNd_30 : DAGTree jrecordNumRegs := .node 19 jdagNd_13 jdagNd_29
def jdagNd_31 : DAGTree jrecordNumRegs := .leaf (.dec ⟨8, by decide⟩)
def jdagNd_178 : DAGTree jrecordNumRegs := .leaf (.incBreak ⟨0, by decide⟩ 2)
def jdagNd_32 : DAGTree jrecordNumRegs := .node 2 jdagNd_31 jdagNd_178
def jdagNd_33 : DAGTree jrecordNumRegs := .leaf (.dec ⟨0, by decide⟩)
def jdagNd_34 : DAGTree jrecordNumRegs := .leaf (.inc ⟨7, by decide⟩)
def jdagNd_35 : DAGTree jrecordNumRegs := .node 2 jdagNd_34 jdagNd_21
def jdagNd_36 : DAGTree jrecordNumRegs := .node 3 jdagNd_33 jdagNd_35
def jdagNd_37 : DAGTree jrecordNumRegs := .leaf (.incContinue ⟨0, by decide⟩ 1)
def jdagNd_38 : DAGTree jrecordNumRegs := .leaf (.decCont1 ⟨6, by decide⟩)
def jdagNd_39 : DAGTree jrecordNumRegs := .node 2 jdagNd_1 jdagNd_37
def jdagNd_40 : DAGTree jrecordNumRegs := .node 5 jdagNd_32 jdagNd_36
def jdagNd_41 : DAGTree jrecordNumRegs := .node 7 jdagNd_40 jdagNd_39
def jdagNd_42 : DAGTree jrecordNumRegs := .node 6 jdagNd_31 jdagNd_22
def jdagNd_43 : DAGTree jrecordNumRegs := .leaf (.incContinue ⟨8, by decide⟩ 1)
def jdagNd_44 : DAGTree jrecordNumRegs := .node 2 jdagNd_17 jdagNd_43
def jdagNd_45 : DAGTree jrecordNumRegs := .node 8 jdagNd_42 jdagNd_44
def jdagNd_46 : DAGTree jrecordNumRegs := .leaf (.incContinue ⟨3, by decide⟩ 1)
def jdagNd_47 : DAGTree jrecordNumRegs := .node 2 jdagNd_1 jdagNd_46
def jdagNd_48 : DAGTree jrecordNumRegs := .node 10 jdagNd_45 jdagNd_47
def jdagNd_49 : DAGTree jrecordNumRegs := .node 17 jdagNd_41 jdagNd_48
def jdagNd_50 : DAGTree jrecordNumRegs := .leaf (.dec ⟨3, by decide⟩)
def jdagNd_51 : DAGTree jrecordNumRegs := .node 2 jdagNd_14 jdagNd_18
def jdagNd_52 : DAGTree jrecordNumRegs := .leaf (.inc ⟨1, by decide⟩)
def jdagNd_53 : DAGTree jrecordNumRegs := .leaf (.dec ⟨1, by decide⟩)
def jdagNd_54 : DAGTree jrecordNumRegs := .node 2 jdagNd_53 jdagNd_18
def jdagNd_55 : DAGTree jrecordNumRegs := .node 4 jdagNd_16 jdagNd_54
def jdagNd_56 : DAGTree jrecordNumRegs := .node 5 jdagNd_55 jdagNd_38
def jdagNd_57 : DAGTree jrecordNumRegs := .node 6 jdagNd_52 jdagNd_56
def jdagNd_58 : DAGTree jrecordNumRegs := .node 8 jdagNd_57 jdagNd_25
def jdagNd_59 : DAGTree jrecordNumRegs := .node 10 jdagNd_51 jdagNd_58
def jdagNd_60 : DAGTree jrecordNumRegs := .node 2 jdagNd_52 jdagNd_21
def jdagNd_61 : DAGTree jrecordNumRegs := .node 3 jdagNd_0 jdagNd_60
def jdagNd_62 : DAGTree jrecordNumRegs := .node 5 jdagNd_61 jdagNd_28
def jdagNd_63 : DAGTree jrecordNumRegs := .node 15 jdagNd_59 jdagNd_62
def jdagNd_64 : DAGTree jrecordNumRegs := .leaf (.dec ⟨4, by decide⟩)
def jdagNd_65 : DAGTree jrecordNumRegs := .node 3 jdagNd_64 jdagNd_60
def jdagNd_66 : DAGTree jrecordNumRegs := .leaf (.incContinue ⟨4, by decide⟩ 1)
def jdagNd_67 : DAGTree jrecordNumRegs := .node 2 jdagNd_1 jdagNd_66
def jdagNd_68 : DAGTree jrecordNumRegs := .node 5 jdagNd_65 jdagNd_67
def jdagNd_69 : DAGTree jrecordNumRegs := .node 15 jdagNd_59 jdagNd_68
def jdagNd_70 : DAGTree jrecordNumRegs := .node 2 jdagNd_52 jdagNd_52
def jdagNd_71 : DAGTree jrecordNumRegs := .node 4 jdagNd_70 jdagNd_70
def jdagNd_72 : DAGTree jrecordNumRegs := .leaf (.decCont1 ⟨7, by decide⟩)
def jdagNd_73 : DAGTree jrecordNumRegs := .node 5 jdagNd_71 jdagNd_72
def jdagNd_74 : DAGTree jrecordNumRegs := .node 11 jdagNd_57 jdagNd_73
def jdagNd_75 : DAGTree jrecordNumRegs := .node 19 jdagNd_26 jdagNd_74
def jdagNd_76 : DAGTree jrecordNumRegs := .node 34 jdagNd_69 jdagNd_75
def jdagNd_77 : DAGTree jrecordNumRegs := .node 35 jdagNd_76 jdagNd_52
def jdagNd_78 : DAGTree jrecordNumRegs := .node 50 jdagNd_63 jdagNd_77
def jdagNd_79 : DAGTree jrecordNumRegs := .node 10 jdagNd_45 jdagNd_28
def jdagNd_80 : DAGTree jrecordNumRegs := .node 60 jdagNd_78 jdagNd_79
def jdagNd_81 : DAGTree jrecordNumRegs := .node 3 jdagNd_50 jdagNd_60
def jdagNd_82 : DAGTree jrecordNumRegs := .node 5 jdagNd_81 jdagNd_47
def jdagNd_83 : DAGTree jrecordNumRegs := .node 15 jdagNd_59 jdagNd_82
def jdagNd_84 : DAGTree jrecordNumRegs := .node 49 jdagNd_83 jdagNd_76
def jdagNd_85 : DAGTree jrecordNumRegs := .node 10 jdagNd_45 jdagNd_67
def jdagNd_86 : DAGTree jrecordNumRegs := .node 44 jdagNd_85 jdagNd_76
def jdagNd_87 : DAGTree jrecordNumRegs := .node 93 jdagNd_84 jdagNd_86
def jdagNd_88 : DAGTree jrecordNumRegs := .node 34 jdagNd_83 jdagNd_75
def jdagNd_89 : DAGTree jrecordNumRegs := .node 49 jdagNd_69 jdagNd_88
def jdagNd_90 : DAGTree jrecordNumRegs := .node 49 jdagNd_63 jdagNd_88
def jdagNd_91 : DAGTree jrecordNumRegs := .node 34 jdagNd_63 jdagNd_75
def jdagNd_92 : DAGTree jrecordNumRegs := .node 35 jdagNd_91 jdagNd_52
def jdagNd_93 : DAGTree jrecordNumRegs := .node 36 jdagNd_92 jdagNd_52
def jdagNd_94 : DAGTree jrecordNumRegs := .node 51 jdagNd_69 jdagNd_93
def jdagNd_95 : DAGTree jrecordNumRegs := .node 70 jdagNd_75 jdagNd_94
def jdagNd_96 : DAGTree jrecordNumRegs := .node 89 jdagNd_75 jdagNd_95
def jdagNd_97 : DAGTree jrecordNumRegs := .node 20 jdagNd_52 jdagNd_75
def jdagNd_98 : DAGTree jrecordNumRegs := .node 21 jdagNd_52 jdagNd_97
def jdagNd_99 : DAGTree jrecordNumRegs := .node 31 jdagNd_59 jdagNd_98
def jdagNd_100 : DAGTree jrecordNumRegs := .node 66 jdagNd_92 jdagNd_99
def jdagNd_101 : DAGTree jrecordNumRegs := .node 67 jdagNd_52 jdagNd_100
def jdagNd_102 : DAGTree jrecordNumRegs := .node 36 jdagNd_52 jdagNd_77
def jdagNd_103 : DAGTree jrecordNumRegs := .node 85 jdagNd_90 jdagNd_102
def jdagNd_104 : DAGTree jrecordNumRegs := .node 152 jdagNd_101 jdagNd_103
def jdagNd_105 : DAGTree jrecordNumRegs := .node 54 jdagNd_88 jdagNd_97
def jdagNd_106 : DAGTree jrecordNumRegs := .node 81 jdagNd_83 jdagNd_100
def jdagNd_107 : DAGTree jrecordNumRegs := .node 135 jdagNd_105 jdagNd_106
def jdagNd_108 : DAGTree jrecordNumRegs := .node 185 jdagNd_78 jdagNd_107
def jdagNd_109 : DAGTree jrecordNumRegs := .node 81 jdagNd_69 jdagNd_100
def jdagNd_110 : DAGTree jrecordNumRegs := .node 116 jdagNd_92 jdagNd_109
def jdagNd_111 : DAGTree jrecordNumRegs := .node 150 jdagNd_76 jdagNd_110
def jdagNd_112 : DAGTree jrecordNumRegs := .node 140 jdagNd_96 jdagNd_94
def jdagNd_113 : DAGTree jrecordNumRegs := .node 155 jdagNd_83 jdagNd_112
def jdagNd_114 : DAGTree jrecordNumRegs := .node 51 jdagNd_83 jdagNd_93
def jdagNd_115 : DAGTree jrecordNumRegs := .node 55 jdagNd_98 jdagNd_88
def jdagNd_116 : DAGTree jrecordNumRegs := .node 56 jdagNd_115 jdagNd_52
def jdagNd_117 : DAGTree jrecordNumRegs := .node 105 jdagNd_84 jdagNd_116
def jdagNd_118 : DAGTree jrecordNumRegs := .node 51 jdagNd_90 jdagNd_70
def jdagNd_119 : DAGTree jrecordNumRegs := .node 105 jdagNd_89 jdagNd_116
def jdagNd_120 : DAGTree jrecordNumRegs := .node 156 jdagNd_118 jdagNd_119
def jdagNd_121 : DAGTree jrecordNumRegs := .node 261 jdagNd_117 jdagNd_120
def jdagNd_122 : DAGTree jrecordNumRegs := .node 312 jdagNd_114 jdagNd_121
def jdagNd_123 : DAGTree jrecordNumRegs := .node 101 jdagNd_99 jdagNd_95
def jdagNd_124 : DAGTree jrecordNumRegs := .node 121 jdagNd_123 jdagNd_97
def jdagNd_125 : DAGTree jrecordNumRegs := .node 85 jdagNd_75 jdagNd_100
def jdagNd_126 : DAGTree jrecordNumRegs := .node 104 jdagNd_125 jdagNd_75
def jdagNd_127 : DAGTree jrecordNumRegs := .node 155 jdagNd_114 jdagNd_126
def jdagNd_128 : DAGTree jrecordNumRegs := .node 170 jdagNd_83 jdagNd_127
def jdagNd_129 : DAGTree jrecordNumRegs := .node 205 jdagNd_128 jdagNd_92
def jdagNd_130 : DAGTree jrecordNumRegs := .node 220 jdagNd_83 jdagNd_129
def jdagNd_131 : DAGTree jrecordNumRegs := .node 171 jdagNd_83 jdagNd_120
def jdagNd_132 : DAGTree jrecordNumRegs := .node 391 jdagNd_130 jdagNd_131
def jdagNd_133 : DAGTree jrecordNumRegs := .node 54 jdagNd_75 jdagNd_77
def jdagNd_134 : DAGTree jrecordNumRegs := .node 209 jdagNd_133 jdagNd_127
def jdagNd_135 : DAGTree jrecordNumRegs := .node 240 jdagNd_99 jdagNd_134
def jdagNd_136 : DAGTree jrecordNumRegs := .node 294 jdagNd_133 jdagNd_135
def jdagNd_137 : DAGTree jrecordNumRegs := .node 514 jdagNd_130 jdagNd_136
def jdagNd_138 : DAGTree jrecordNumRegs := .node 50 jdagNd_75 jdagNd_99
def jdagNd_139 : DAGTree jrecordNumRegs := .leaf (.inc ⟨7, by decide⟩)
def jdagNd_140 : DAGTree jrecordNumRegs := .node 2 jdagNd_139 jdagNd_21
def jdagNd_141 : DAGTree jrecordNumRegs := .node 3 jdagNd_50 jdagNd_140
def jdagNd_142 : DAGTree jrecordNumRegs := .node 53 jdagNd_138 jdagNd_141
def jdagNd_143 : DAGTree jrecordNumRegs := .leaf (.clrDec ⟨1, by decide⟩)
def jdagNd_144 : DAGTree jrecordNumRegs := .node 9 jdagNd_11 jdagNd_143
def jdagNd_145 : DAGTree jrecordNumRegs := .node 11 jdagNd_144 jdagNd_19
def jdagNd_146 : DAGTree jrecordNumRegs := .node 2 jdagNd_64 jdagNd_27
def jdagNd_147 : DAGTree jrecordNumRegs := .node 10 jdagNd_146 jdagNd_11
def jdagNd_148 : DAGTree jrecordNumRegs := .node 21 jdagNd_145 jdagNd_147
def jdagNd_149 : DAGTree jrecordNumRegs := .node 74 jdagNd_142 jdagNd_148
def jdagNd_150 : DAGTree jrecordNumRegs := .node 128 jdagNd_105 jdagNd_149
def jdagNd_151 : DAGTree jrecordNumRegs := .node 642 jdagNd_137 jdagNd_150
def jdagNd_152 : DAGTree jrecordNumRegs := .node 1033 jdagNd_132 jdagNd_151
def jdagNd_153 : DAGTree jrecordNumRegs := .node 1154 jdagNd_124 jdagNd_152
def jdagNd_154 : DAGTree jrecordNumRegs := .node 1466 jdagNd_122 jdagNd_153
def jdagNd_155 : DAGTree jrecordNumRegs := .node 1520 jdagNd_105 jdagNd_154
def jdagNd_156 : DAGTree jrecordNumRegs := .node 1675 jdagNd_113 jdagNd_155
def jdagNd_157 : DAGTree jrecordNumRegs := .node 1825 jdagNd_111 jdagNd_156
def jdagNd_158 : DAGTree jrecordNumRegs := .node 2010 jdagNd_108 jdagNd_157
def jdagNd_159 : DAGTree jrecordNumRegs := .node 2162 jdagNd_104 jdagNd_158
def jdagNd_160 : DAGTree jrecordNumRegs := .node 2251 jdagNd_96 jdagNd_159
def jdagNd_161 : DAGTree jrecordNumRegs := .node 2300 jdagNd_90 jdagNd_160
def jdagNd_162 : DAGTree jrecordNumRegs := .node 2349 jdagNd_89 jdagNd_161
def jdagNd_163 : DAGTree jrecordNumRegs := .node 2442 jdagNd_87 jdagNd_162
def jselfJoin_0 : DAGTree jrecordNumRegs := .node 34 jdagNd_69 jdagNd_75
def jselfJoin_1 : DAGTree jrecordNumRegs := .node 35 jselfJoin_0 jdagNd_52
def jselfJoin_2 : DAGTree jrecordNumRegs := .node 50 jdagNd_63 jselfJoin_1
def jselfJoin_3 : DAGTree jrecordNumRegs := .node 49 jdagNd_83 jselfJoin_0
def jselfJoin_4 : DAGTree jrecordNumRegs := .node 54 jdagNd_86 jdagNd_79
def jselfJoin_5 : DAGTree jrecordNumRegs := .node 103 jselfJoin_3 jselfJoin_4
def jselfJoin_6 : DAGTree jrecordNumRegs := .node 153 jselfJoin_2 jselfJoin_5
def jselfJoin_7 : DAGTree jrecordNumRegs := .node 34 jdagNd_83 jdagNd_75
def jselfJoin_8 : DAGTree jrecordNumRegs := .node 49 jdagNd_69 jselfJoin_7
def jselfJoin_9 : DAGTree jrecordNumRegs := .node 49 jdagNd_63 jselfJoin_7
def jselfJoin_10 : DAGTree jrecordNumRegs := .node 38 jdagNd_75 jdagNd_75
def jselfJoin_11 : DAGTree jrecordNumRegs := .node 69 jselfJoin_7 jselfJoin_1
def jselfJoin_12 : DAGTree jrecordNumRegs := .node 103 jselfJoin_7 jselfJoin_11
def jselfJoin_13 : DAGTree jrecordNumRegs := .node 153 jselfJoin_2 jselfJoin_12
def jselfJoin_14 : DAGTree jrecordNumRegs := .node 50 jdagNd_83 jselfJoin_1
def jselfJoin_15 : DAGTree jrecordNumRegs := .node 21 jdagNd_70 jdagNd_75
def jselfJoin_16 : DAGTree jrecordNumRegs := .node 55 jselfJoin_0 jselfJoin_15
def jselfJoin_17 : DAGTree jrecordNumRegs := .node 70 jdagNd_69 jselfJoin_16
def jselfJoin_18 : DAGTree jrecordNumRegs := .node 34 jdagNd_63 jdagNd_75
def jselfJoin_19 : DAGTree jrecordNumRegs := .node 55 jselfJoin_18 jselfJoin_15
def jselfJoin_20 : DAGTree jrecordNumRegs := .node 70 jdagNd_83 jselfJoin_19
def jselfJoin_21 : DAGTree jrecordNumRegs := .node 72 jdagNd_70 jselfJoin_20
def jselfJoin_22 : DAGTree jrecordNumRegs := .node 121 jselfJoin_3 jselfJoin_21
def jselfJoin_23 : DAGTree jrecordNumRegs := .node 140 jdagNd_75 jselfJoin_22
def jselfJoin_24 : DAGTree jrecordNumRegs := .node 174 jselfJoin_18 jselfJoin_23
def jselfJoin_25 : DAGTree jrecordNumRegs := .node 244 jselfJoin_17 jselfJoin_24
def jselfJoin_26 : DAGTree jrecordNumRegs := .node 294 jselfJoin_14 jselfJoin_25
def jselfJoin_27 : DAGTree jrecordNumRegs := .node 51 jselfJoin_8 jdagNd_70
def jselfJoin_28 : DAGTree jrecordNumRegs := .node 345 jselfJoin_26 jselfJoin_27
def jselfJoin_29 : DAGTree jrecordNumRegs := .node 498 jselfJoin_13 jselfJoin_28
def jselfJoin_30 : DAGTree jrecordNumRegs := .node 536 jselfJoin_10 jselfJoin_29
def jselfJoin_31 : DAGTree jrecordNumRegs := .node 585 jselfJoin_9 jselfJoin_30
def jselfJoin_32 : DAGTree jrecordNumRegs := .node 51 jselfJoin_9 jdagNd_70
def jselfJoin_33 : DAGTree jrecordNumRegs := .node 71 jselfJoin_2 jselfJoin_15
def jselfJoin_34 : DAGTree jrecordNumRegs := .node 90 jdagNd_75 jselfJoin_33
def jselfJoin_35 : DAGTree jrecordNumRegs := .node 70 jdagNd_69 jselfJoin_19
def jselfJoin_36 : DAGTree jrecordNumRegs := .node 85 jdagNd_83 jselfJoin_35
def jselfJoin_37 : DAGTree jrecordNumRegs := .node 35 jselfJoin_7 jdagNd_52
def jselfJoin_38 : DAGTree jrecordNumRegs := .node 120 jselfJoin_36 jselfJoin_37
def jselfJoin_39 : DAGTree jrecordNumRegs := .node 175 jselfJoin_23 jselfJoin_37
def jselfJoin_40 : DAGTree jrecordNumRegs := .node 295 jselfJoin_38 jselfJoin_39
def jselfJoin_41 : DAGTree jrecordNumRegs := .node 380 jselfJoin_36 jselfJoin_40
def jselfJoin_42 : DAGTree jrecordNumRegs := .node 172 jselfJoin_12 jselfJoin_11
def jselfJoin_43 : DAGTree jrecordNumRegs := .node 223 jselfJoin_27 jselfJoin_42
def jselfJoin_44 : DAGTree jrecordNumRegs := .node 603 jselfJoin_41 jselfJoin_43
def jselfJoin_45 : DAGTree jrecordNumRegs := .node 693 jselfJoin_34 jselfJoin_44
def jselfJoin_46 : DAGTree jrecordNumRegs := .node 783 jselfJoin_34 jselfJoin_45
def jselfJoin_47 : DAGTree jrecordNumRegs := .node 35 jselfJoin_18 jdagNd_52
def jselfJoin_48 : DAGTree jrecordNumRegs := .node 54 jdagNd_75 jselfJoin_47
def jselfJoin_49 : DAGTree jrecordNumRegs := .node 69 jselfJoin_7 jselfJoin_47
def jselfJoin_50 : DAGTree jrecordNumRegs := .node 123 jselfJoin_48 jselfJoin_49
def jselfJoin_51 : DAGTree jrecordNumRegs := .node 54 jdagNd_75 jselfJoin_1
def jselfJoin_52 : DAGTree jrecordNumRegs := .node 277 jselfJoin_51 jselfJoin_43
def jselfJoin_53 : DAGTree jrecordNumRegs := .node 89 jselfJoin_51 jselfJoin_37
def jselfJoin_54 : DAGTree jrecordNumRegs := .node 73 jselfJoin_17 jdagNd_141
def jselfJoin_55 : DAGTree jrecordNumRegs := .node 94 jselfJoin_54 jdagNd_148
def jselfJoin_56 : DAGTree jrecordNumRegs := .node 132 jselfJoin_10 jselfJoin_55
def jselfJoin_57 : DAGTree jrecordNumRegs := .node 221 jselfJoin_53 jselfJoin_56
def jselfJoin_58 : DAGTree jrecordNumRegs := .node 292 jselfJoin_33 jselfJoin_57
def jselfJoin_59 : DAGTree jrecordNumRegs := .node 569 jselfJoin_52 jselfJoin_58
def jselfJoin_60 : DAGTree jrecordNumRegs := .node 620 jselfJoin_27 jselfJoin_59
def jselfJoin_61 : DAGTree jrecordNumRegs := .node 743 jselfJoin_50 jselfJoin_60
def jselfJoin_62 : DAGTree jrecordNumRegs := .node 1526 jselfJoin_46 jselfJoin_61
def jselfJoin_63 : DAGTree jrecordNumRegs := .node 1577 jselfJoin_32 jselfJoin_62
def jselfJoin_64 : DAGTree jrecordNumRegs := .node 2162 jselfJoin_31 jselfJoin_63
def jselfJoin_65 : DAGTree jrecordNumRegs := .node 2211 jselfJoin_8 jselfJoin_64
def jselfJoin_66 : DAGTree jrecordNumRegs := .node 2364 jselfJoin_6 jselfJoin_65
def jdagNd_164 : DAGTree jrecordNumRegs := jselfJoin_66
def jdagNd_165 : DAGTree jrecordNumRegs := .node 2365 jdagNd_50 jdagNd_164
def jdagNd_166 : DAGTree jrecordNumRegs := .node 23 jdagNd_11 jdagNd_69
def jdagNd_167 : DAGTree jrecordNumRegs := .node 10 jdagNd_54 jdagNd_11
def jdagNd_168 : DAGTree jrecordNumRegs := .node 54 jdagNd_86 jdagNd_167
def jdagNd_169 : DAGTree jrecordNumRegs := .node 2419 jdagNd_165 jdagNd_168
def jdagNd_170 : DAGTree jrecordNumRegs := .node 30 jdagNd_69 jdagNd_83
def jdagNd_171 : DAGTree jrecordNumRegs := .node 2449 jdagNd_169 jdagNd_170
def jdagNd_172 : DAGTree jrecordNumRegs := .node 2450 jdagNd_50 jdagNd_171
def jdagNd_173 : DAGTree jrecordNumRegs := .node 7 jdagNd_54 jdagNd_62
def jdagNd_174 : DAGTree jrecordNumRegs := .node 2457 jdagNd_172 jdagNd_173
def jdagNd_175 : DAGTree jrecordNumRegs := .node 2474 jdagNd_49 jdagNd_174
def jdagNd_176 : DAGTree jrecordNumRegs := .node 2475 jdagNd_175 jdagNd_21
def jdagNd_177 : DAGTree jrecordNumRegs := .node 2494 jdagNd_30 jdagNd_176

def jrecordTree : DAGTree jrecordNumRegs := jdagNd_177

abbrev jrecordProgLen : ℕ := 2494

theorem jrecordTree_size : jrecordTree.size = jrecordProgLen := by decide +kernel
theorem jrecordTree_wellFormed : jrecordTree.wellFormed = true := by decide +kernel

def jrecordPhysReg (r : Fin jrecordNumRegs) : Fin jrecordNumRegs :=
  match r with
  | ⟨0, _⟩ => ⟨6, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨7, by decide⟩
  | ⟨6, _⟩ => ⟨8, by decide⟩
  | ⟨7, _⟩ => ⟨1, by decide⟩
  | ⟨8, _⟩ => ⟨0, by decide⟩

def jrecordInvPhysReg (r : Fin jrecordNumRegs) : Fin jrecordNumRegs :=
  match r with
  | ⟨0, _⟩ => ⟨8, by decide⟩
  | ⟨1, _⟩ => ⟨7, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨2, by decide⟩
  | ⟨4, _⟩ => ⟨3, by decide⟩
  | ⟨5, _⟩ => ⟨4, by decide⟩
  | ⟨6, _⟩ => ⟨0, by decide⟩
  | ⟨7, _⟩ => ⟨5, by decide⟩
  | ⟨8, _⟩ => ⟨6, by decide⟩

theorem jrecordPerm_inv1 :
    (List.finRange jrecordNumRegs).all (fun r => decide (jrecordInvPhysReg (jrecordPhysReg r) = r)) =
      true := by decide +kernel
theorem jrecordPerm_inv2 :
    (List.finRange jrecordNumRegs).all (fun r => decide (jrecordPhysReg (jrecordInvPhysReg r) = r)) =
      true := by decide +kernel

def jrecordLogicalProg : RMProg jrecordNumRegs jrecordProgLen :=
  fun pc => jrecordTree.toRMProg id (pc.cast jrecordTree_size.symm)

def jrecordProg : RMProg jrecordNumRegs jrecordProgLen :=
  fun pc => jrecordTree.toRMProg jrecordPhysReg (pc.cast jrecordTree_size.symm)

def jrecordInlineProg : RMProg jrecordNumRegs jrecordProgLen :=
  fun pc => jrecordTree.toRMProgInline jrecordPhysReg (pc.cast jrecordTree_size.symm)

def jrecordSitePath (pc : Fin jrecordProgLen) : List Bool :=
  jrecordTree.sitePath (pc.cast jrecordTree_size.symm)

def jrecordLive (_pc : Fin jrecordProgLen) : Bool :=
  true

end ZfcIndependentTm.VMCorrectness
