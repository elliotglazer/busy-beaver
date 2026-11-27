module
public import NF210.MachineSemantics

@[expose] public section

/-! The exact selected 198-state table, numbered by lexicographic state name.
The rendering theorem compares every source row. The SHA-256 is provenance. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CS198.Table
open NF210.TM

abbrev State := Fin 198
def start : State := 191
def decoderRoot : State := 13
def haltGate : State := 176
def stateNames : Array String := #[
"a:CD:1",
"a:CD:5",
"a:CD:6",
"a:CD:7",
"a:CI:0",
"a:CI:1",
"a:CI:2",
"a:CI:3",
"a:CI:4",
"a:CI:5",
"a:CI:6",
"a:CI:7",
"a:CI:8",
"d:0",
"d:1",
"d:10",
"d:101",
"d:102",
"d:104",
"d:105",
"d:108",
"d:109",
"d:11",
"d:116",
"d:118",
"d:12",
"d:126",
"d:127",
"d:129",
"d:13",
"d:130",
"d:134",
"d:14",
"d:142",
"d:143",
"d:144",
"d:145",
"d:146",
"d:147",
"d:148",
"d:149",
"d:15",
"d:150",
"d:151",
"d:152",
"d:153",
"d:154",
"d:155",
"d:157",
"d:158",
"d:159",
"d:16",
"d:160",
"d:161",
"d:162",
"d:163",
"d:164",
"d:165",
"d:166",
"d:17",
"d:18",
"d:19",
"d:2",
"d:20",
"d:21",
"d:22",
"d:23",
"d:24",
"d:25",
"d:26",
"d:28",
"d:29",
"d:3",
"d:30",
"d:31",
"d:32",
"d:33",
"d:39",
"d:40",
"d:42",
"d:43",
"d:44",
"d:45",
"d:46",
"d:47",
"d:49",
"d:5",
"d:50",
"d:51",
"d:52",
"d:53",
"d:54",
"d:55",
"d:56",
"d:57",
"d:59",
"d:6",
"d:60",
"d:61",
"d:62",
"d:63",
"d:64",
"d:65",
"d:66",
"d:67",
"d:68",
"d:69",
"d:7",
"d:70",
"d:71",
"d:73",
"d:74",
"d:75",
"d:76",
"d:77",
"d:78",
"d:79",
"d:8",
"d:80",
"d:82",
"d:83",
"d:84",
"d:85",
"d:87",
"d:97",
"d:98",
"d:99",
"e:0",
"e:1",
"e:10",
"e:11",
"e:12",
"e:13",
"e:14",
"e:15",
"e:16",
"e:17",
"e:18",
"e:19",
"e:2",
"e:20",
"e:21",
"e:22",
"e:23",
"e:24",
"e:25",
"e:26",
"e:27",
"e:28",
"e:29",
"e:3",
"e:30",
"e:31",
"e:32",
"e:33",
"e:34",
"e:35",
"e:4",
"e:5",
"e:6",
"e:7",
"e:8",
"e:9",
"k16share:0",
"k16share:1",
"k:0",
"k:10",
"k:113",
"k:15",
"k:198",
"k:2",
"k:22",
"k:23",
"k:24",
"k:25",
"k:3",
"k:302",
"k:32",
"k:33",
"k:35",
"k:36",
"k:4",
"k:40",
"k:48",
"k:49",
"k:5",
"k:51",
"k:54",
"k:55",
"k:6",
"k:60",
"k:64",
"k:66",
"k:74",
"k:75",
"k:9",
"k:94",
"k:97"]

theorem stateNames_size : stateNames.size = 198 := by decide


def name (q : State) : String :=
  stateNames[q.val]'(by simpa only [stateNames_size] using q.isLt)

/-- A balanced decision tree evaluates quickly inside the kernel. -/
def instructionPair (q : State) : Instruction 198 × Instruction 198 :=
  if q.val < 99 then
    if q.val < 49 then
      if q.val < 24 then
        if q.val < 12 then
          if q.val < 6 then
            if q.val < 3 then
              if q.val < 1 then
                (⟨false, .left, some (109 : State)⟩, ⟨true, .left, some (30 : State)⟩)
              else
                if q.val < 2 then
                  (⟨false, .right, some (173 : State)⟩, ⟨false, .right, some (188 : State)⟩)
                else
                  (⟨false, .left, some (58 : State)⟩, ⟨true, .left, some (98 : State)⟩)
            else
              if q.val < 4 then
                (⟨false, .right, some (173 : State)⟩, ⟨false, .right, some (178 : State)⟩)
              else
                if q.val < 5 then
                  (⟨false, .left, some (78 : State)⟩, ⟨false, .right, some (171 : State)⟩)
                else
                  (⟨false, .right, some (184 : State)⟩, ⟨false, .right, some (174 : State)⟩)
          else
            if q.val < 9 then
              if q.val < 7 then
                (⟨false, .left, some (78 : State)⟩, ⟨false, .right, some (186 : State)⟩)
              else
                if q.val < 8 then
                  (⟨false, .left, some (78 : State)⟩, ⟨false, .right, some (177 : State)⟩)
                else
                  (⟨false, .left, some (78 : State)⟩, ⟨false, .right, some (183 : State)⟩)
            else
              if q.val < 10 then
                (⟨false, .left, some (98 : State)⟩, ⟨true, .left, some (102 : State)⟩)
              else
                if q.val < 11 then
                  (⟨false, .right, some (184 : State)⟩, ⟨false, .right, some (190 : State)⟩)
                else
                  (⟨false, .left, some (98 : State)⟩, ⟨true, .left, some (63 : State)⟩)
        else
          if q.val < 18 then
            if q.val < 15 then
              if q.val < 13 then
                (⟨false, .left, some (78 : State)⟩, ⟨false, .right, some (180 : State)⟩)
              else
                if q.val < 14 then
                  (⟨false, .right, some (14 : State)⟩, ⟨true, .right, some (70 : State)⟩)
                else
                  (⟨false, .right, some (62 : State)⟩, ⟨true, .right, some (65 : State)⟩)
            else
              if q.val < 16 then
                (⟨false, .right, some (2 : State)⟩, ⟨true, .right, some (22 : State)⟩)
              else
                if q.val < 17 then
                  (⟨false, .right, some (17 : State)⟩, ⟨true, .right, some (18 : State)⟩)
                else
                  (⟨false, .right, some (100 : State)⟩, ⟨true, .right, some (125 : State)⟩)
          else
            if q.val < 21 then
              if q.val < 19 then
                (⟨false, .right, some (122 : State)⟩, ⟨true, .right, some (126 : State)⟩)
              else
                if q.val < 20 then
                  (⟨false, .right, some (116 : State)⟩, ⟨true, .right, some (24 : State)⟩)
                else
                  (⟨false, .right, some (5 : State)⟩, ⟨true, .right, some (124 : State)⟩)
            else
              if q.val < 22 then
                (⟨false, .right, some (17 : State)⟩, ⟨true, .right, some (122 : State)⟩)
              else
                if q.val < 23 then
                  (⟨false, .right, some (4 : State)⟩, ⟨false, .left, some (163 : State)⟩)
                else
                  (⟨false, .right, some (125 : State)⟩, ⟨true, .right, some (123 : State)⟩)
      else
        if q.val < 36 then
          if q.val < 30 then
            if q.val < 27 then
              if q.val < 25 then
                (⟨false, .left, some (27 : State)⟩, ⟨true, .right, some (123 : State)⟩)
              else
                if q.val < 26 then
                  (⟨false, .right, some (29 : State)⟩, ⟨true, .right, some (63 : State)⟩)
                else
                  (⟨false, .right, some (20 : State)⟩, ⟨true, .right, some (27 : State)⟩)
            else
              if q.val < 28 then
                (⟨false, .right, some (80 : State)⟩, ⟨true, .right, some (19 : State)⟩)
              else
                if q.val < 29 then
                  (⟨false, .right, some (30 : State)⟩, ⟨true, .right, some (111 : State)⟩)
                else
                  (⟨false, .right, some (12 : State)⟩, ⟨true, .right, some (32 : State)⟩)
          else
            if q.val < 33 then
              if q.val < 31 then
                (⟨false, .right, some (5 : State)⟩, ⟨true, .right, some (123 : State)⟩)
              else
                if q.val < 32 then
                  (⟨false, .right, some (122 : State)⟩, ⟨true, .right, some (21 : State)⟩)
                else
                  (⟨false, .right, some (41 : State)⟩, ⟨false, .left, some (163 : State)⟩)
            else
              if q.val < 34 then
                (⟨false, .right, some (122 : State)⟩, ⟨true, .right, some (30 : State)⟩)
              else
                if q.val < 35 then
                  (⟨false, .right, some (35 : State)⟩, ⟨true, .right, some (36 : State)⟩)
                else
                  (⟨false, .left, some (121 : State)⟩, ⟨true, .right, some (33 : State)⟩)
        else
          if q.val < 42 then
            if q.val < 39 then
              if q.val < 37 then
                (⟨false, .right, some (123 : State)⟩, ⟨true, .right, some (111 : State)⟩)
              else
                if q.val < 38 then
                  (⟨false, .right, some (38 : State)⟩, ⟨true, .right, some (39 : State)⟩)
                else
                  (⟨false, .right, some (8 : State)⟩, ⟨false, .left, some (164 : State)⟩)
            else
              if q.val < 40 then
                (⟨false, .right, some (1 : State)⟩, ⟨false, .left, some (170 : State)⟩)
              else
                if q.val < 41 then
                  (⟨false, .right, some (42 : State)⟩, ⟨true, .right, some (43 : State)⟩)
                else
                  (⟨false, .right, some (11 : State)⟩, ⟨true, .right, some (51 : State)⟩)
          else
            if q.val < 45 then
              if q.val < 43 then
                (⟨false, .right, some (8 : State)⟩, ⟨true, .right, some (116 : State)⟩)
              else
                if q.val < 44 then
                  (⟨false, .right, some (44 : State)⟩, ⟨true, .right, some (120 : State)⟩)
                else
                  (⟨false, .right, some (45 : State)⟩, ⟨true, .right, some (39 : State)⟩)
            else
              if q.val < 47 then
                if q.val < 46 then
                  (⟨false, .right, some (1 : State)⟩, ⟨true, .right, some (46 : State)⟩)
                else
                  (⟨false, .right, some (1 : State)⟩, ⟨true, .right, some (47 : State)⟩)
              else
                if q.val < 48 then
                  (⟨false, .right, some (1 : State)⟩, ⟨true, .right, some (1 : State)⟩)
                else
                  (⟨false, .right, some (111 : State)⟩, ⟨true, .right, some (49 : State)⟩)
    else
      if q.val < 74 then
        if q.val < 61 then
          if q.val < 55 then
            if q.val < 52 then
              if q.val < 50 then
                (⟨false, .right, some (50 : State)⟩, ⟨true, .right, some (56 : State)⟩)
              else
                if q.val < 51 then
                  (⟨false, .right, some (82 : State)⟩, ⟨true, .right, some (52 : State)⟩)
                else
                  (⟨false, .right, some (59 : State)⟩, ⟨true, .right, some (60 : State)⟩)
            else
              if q.val < 53 then
                (⟨false, .right, some (2 : State)⟩, ⟨true, .right, some (53 : State)⟩)
              else
                if q.val < 54 then
                  (⟨false, .right, some (54 : State)⟩, ⟨true, .right, some (55 : State)⟩)
                else
                  (⟨false, .right, some (1 : State)⟩, ⟨false, .left, some (163 : State)⟩)
          else
            if q.val < 58 then
              if q.val < 56 then
                (⟨false, .right, some (9 : State)⟩, ⟨true, .right, some (77 : State)⟩)
              else
                if q.val < 57 then
                  (⟨false, .right, some (57 : State)⟩, ⟨true, .right, some (37 : State)⟩)
                else
                  (⟨false, .right, some (58 : State)⟩, ⟨true, .right, some (101 : State)⟩)
            else
              if q.val < 59 then
                (⟨false, .right, some (1 : State)⟩, ⟨true, .left, some (51 : State)⟩)
              else
                if q.val < 60 then
                  (⟨false, .right, some (2 : State)⟩, ⟨false, .left, some (176 : State)⟩)
                else
                  (⟨false, .right, some (3 : State)⟩, ⟨true, .right, some (61 : State)⟩)
        else
          if q.val < 67 then
            if q.val < 64 then
              if q.val < 62 then
                (⟨false, .right, some (10 : State)⟩, ⟨false, .left, some (163 : State)⟩)
              else
                if q.val < 63 then
                  (⟨false, .right, some (72 : State)⟩, ⟨true, .right, some (25 : State)⟩)
                else
                  (⟨false, .right, some (3 : State)⟩, ⟨true, .right, some (64 : State)⟩)
            else
              if q.val < 65 then
                (⟨false, .right, some (12 : State)⟩, ⟨false, .left, some (163 : State)⟩)
              else
                if q.val < 66 then
                  (⟨false, .right, some (66 : State)⟩, ⟨true, .right, some (68 : State)⟩)
                else
                  (⟨false, .right, some (2 : State)⟩, ⟨true, .right, some (67 : State)⟩)
          else
            if q.val < 70 then
              if q.val < 68 then
                (⟨false, .right, some (7 : State)⟩, ⟨false, .left, some (163 : State)⟩)
              else
                if q.val < 69 then
                  (⟨false, .right, some (25 : State)⟩, ⟨true, .right, some (69 : State)⟩)
                else
                  (⟨false, .right, some (2 : State)⟩, ⟨true, .right, some (38 : State)⟩)
            else
              if q.val < 72 then
                if q.val < 71 then
                  (⟨false, .right, some (71 : State)⟩, ⟨true, .right, some (40 : State)⟩)
                else
                  (⟨false, .right, some (7 : State)⟩, ⟨true, .right, some (73 : State)⟩)
              else
                if q.val < 73 then
                  (⟨false, .right, some (117 : State)⟩, ⟨true, .right, some (86 : State)⟩)
                else
                  (⟨false, .right, some (74 : State)⟩, ⟨false, .left, some (54 : State)⟩)
      else
        if q.val < 86 then
          if q.val < 80 then
            if q.val < 77 then
              if q.val < 75 then
                (⟨false, .right, some (75 : State)⟩, ⟨true, .right, some (48 : State)⟩)
              else
                if q.val < 76 then
                  (⟨false, .right, some (7 : State)⟩, ⟨true, .right, some (76 : State)⟩)
                else
                  (⟨false, .right, some (156 : State)⟩, ⟨false, .left, some (163 : State)⟩)
            else
              if q.val < 78 then
                (⟨false, .right, some (2 : State)⟩, ⟨true, .right, some (78 : State)⟩)
              else
                if q.val < 79 then
                  (⟨false, .left, some (53 : State)⟩, ⟨false, .left, some (163 : State)⟩)
                else
                  (⟨false, .right, some (80 : State)⟩, ⟨true, .right, some (100 : State)⟩)
          else
            if q.val < 83 then
              if q.val < 81 then
                (⟨false, .right, some (81 : State)⟩, ⟨true, .right, some (95 : State)⟩)
              else
                if q.val < 82 then
                  (⟨false, .right, some (82 : State)⟩, ⟨true, .right, some (83 : State)⟩)
                else
                  (⟨false, .right, some (0 : State)⟩, ⟨true, .right, some (61 : State)⟩)
            else
              if q.val < 84 then
                (⟨false, .right, some (84 : State)⟩, ⟨true, .right, some (85 : State)⟩)
              else
                if q.val < 85 then
                  (⟨false, .right, some (6 : State)⟩, ⟨true, .right, some (11 : State)⟩)
                else
                  (⟨false, .right, some (87 : State)⟩, ⟨true, .right, some (94 : State)⟩)
        else
          if q.val < 92 then
            if q.val < 89 then
              if q.val < 87 then
                (⟨false, .right, some (4 : State)⟩, ⟨true, .right, some (96 : State)⟩)
              else
                if q.val < 88 then
                  (⟨false, .right, some (88 : State)⟩, ⟨true, .right, some (90 : State)⟩)
                else
                  (⟨false, .right, some (0 : State)⟩, ⟨true, .right, some (89 : State)⟩)
            else
              if q.val < 90 then
                (⟨false, .right, some (11 : State)⟩, ⟨true, .right, some (2 : State)⟩)
              else
                if q.val < 91 then
                  (⟨false, .right, some (2 : State)⟩, ⟨true, .right, some (91 : State)⟩)
                else
                  (⟨false, .right, some (92 : State)⟩, ⟨false, .left, some (54 : State)⟩)
          else
            if q.val < 95 then
              if q.val < 93 then
                (⟨false, .right, some (11 : State)⟩, ⟨true, .right, some (93 : State)⟩)
              else
                if q.val < 94 then
                  (⟨false, .left, some (68 : State)⟩, ⟨true, .right, some (11 : State)⟩)
                else
                  (⟨false, .right, some (3 : State)⟩, ⟨true, .right, some (106 : State)⟩)
            else
              if q.val < 97 then
                if q.val < 96 then
                  (⟨false, .right, some (97 : State)⟩, ⟨true, .right, some (66 : State)⟩)
                else
                  (⟨false, .right, some (107 : State)⟩, ⟨true, .right, some (15 : State)⟩)
              else
                if q.val < 98 then
                  (⟨false, .right, some (7 : State)⟩, ⟨true, .right, some (98 : State)⟩)
                else
                  (⟨false, .right, some (10 : State)⟩, ⟨true, .right, some (99 : State)⟩)
  else
    if q.val < 148 then
      if q.val < 123 then
        if q.val < 111 then
          if q.val < 105 then
            if q.val < 102 then
              if q.val < 100 then
                (⟨false, .right, some (5 : State)⟩, ⟨false, .left, some (54 : State)⟩)
              else
                if q.val < 101 then
                  (⟨false, .right, some (81 : State)⟩, ⟨true, .right, some (101 : State)⟩)
                else
                  (⟨false, .right, some (102 : State)⟩, ⟨true, .right, some (69 : State)⟩)
            else
              if q.val < 103 then
                (⟨false, .left, some (37 : State)⟩, ⟨true, .right, some (98 : State)⟩)
              else
                if q.val < 104 then
                  (⟨false, .right, some (68 : State)⟩, ⟨true, .right, some (104 : State)⟩)
                else
                  (⟨false, .right, some (105 : State)⟩, ⟨true, .right, some (108 : State)⟩)
          else
            if q.val < 108 then
              if q.val < 106 then
                (⟨false, .right, some (106 : State)⟩, ⟨true, .right, some (94 : State)⟩)
              else
                if q.val < 107 then
                  (⟨false, .right, some (6 : State)⟩, ⟨true, .left, some (93 : State)⟩)
                else
                  (⟨false, .right, some (4 : State)⟩, ⟨true, .right, some (117 : State)⟩)
            else
              if q.val < 109 then
                (⟨false, .right, some (87 : State)⟩, ⟨true, .right, some (109 : State)⟩)
              else
                if q.val < 110 then
                  (⟨false, .right, some (3 : State)⟩, ⟨true, .right, some (9 : State)⟩)
                else
                  (⟨false, .right, some (111 : State)⟩, ⟨true, .right, some (112 : State)⟩)
        else
          if q.val < 117 then
            if q.val < 114 then
              if q.val < 112 then
                (⟨false, .left, some (16 : State)⟩, ⟨true, .right, some (104 : State)⟩)
              else
                if q.val < 113 then
                  (⟨false, .right, some (113 : State)⟩, ⟨true, .right, some (115 : State)⟩)
                else
                  (⟨false, .right, some (100 : State)⟩, ⟨true, .right, some (114 : State)⟩)
            else
              if q.val < 115 then
                (⟨false, .right, some (115 : State)⟩, ⟨true, .right, some (116 : State)⟩)
              else
                if q.val < 116 then
                  (⟨false, .right, some (80 : State)⟩, ⟨true, .right, some (104 : State)⟩)
                else
                  (⟨false, .right, some (118 : State)⟩, ⟨true, .right, some (77 : State)⟩)
          else
            if q.val < 120 then
              if q.val < 118 then
                (⟨false, .right, some (12 : State)⟩, ⟨true, .right, some (2 : State)⟩)
              else
                if q.val < 119 then
                  (⟨false, .right, some (81 : State)⟩, ⟨true, .right, some (102 : State)⟩)
                else
                  (⟨false, .right, some (120 : State)⟩, ⟨true, .right, some (121 : State)⟩)
            else
              if q.val < 121 then
                (⟨false, .left, some (126 : State)⟩, ⟨true, .left, some (114 : State)⟩)
              else
                if q.val < 122 then
                  (⟨false, .right, some (122 : State)⟩, ⟨true, .right, some (24 : State)⟩)
                else
                  (⟨false, .left, some (112 : State)⟩, ⟨true, .right, some (24 : State)⟩)
      else
        if q.val < 135 then
          if q.val < 129 then
            if q.val < 126 then
              if q.val < 124 then
                (⟨false, .right, some (104 : State)⟩, ⟨true, .right, some (5 : State)⟩)
              else
                if q.val < 125 then
                  (⟨false, .right, some (125 : State)⟩, ⟨true, .right, some (24 : State)⟩)
                else
                  (⟨false, .left, some (112 : State)⟩, ⟨true, .right, some (123 : State)⟩)
            else
              if q.val < 127 then
                (⟨false, .right, some (123 : State)⟩, ⟨true, .right, some (104 : State)⟩)
              else
                if q.val < 128 then
                  (⟨false, .right, some (103 : State)⟩, ⟨true, .right, some (110 : State)⟩)
                else
                  (⟨false, .right, some (79 : State)⟩, ⟨true, .right, some (127 : State)⟩)
          else
            if q.val < 132 then
              if q.val < 130 then
                (⟨false, .right, some (30 : State)⟩, ⟨true, .right, some (19 : State)⟩)
              else
                if q.val < 131 then
                  (⟨false, .right, some (20 : State)⟩, ⟨true, .right, some (31 : State)⟩)
                else
                  (⟨false, .right, some (130 : State)⟩, ⟨true, .right, some (119 : State)⟩)
            else
              if q.val < 133 then
                (⟨false, .right, some (160 : State)⟩, ⟨true, .right, some (161 : State)⟩)
              else
                if q.val < 134 then
                  (⟨false, .right, some (104 : State)⟩, ⟨true, .right, some (132 : State)⟩)
                else
                  (⟨false, .right, some (160 : State)⟩, ⟨true, .right, some (23 : State)⟩)
        else
          if q.val < 141 then
            if q.val < 138 then
              if q.val < 136 then
                (⟨false, .right, some (133 : State)⟩, ⟨true, .right, some (134 : State)⟩)
              else
                if q.val < 137 then
                  (⟨false, .right, some (160 : State)⟩, ⟨true, .right, some (135 : State)⟩)
                else
                  (⟨false, .right, some (131 : State)⟩, ⟨true, .right, some (136 : State)⟩)
            else
              if q.val < 139 then
                (⟨false, .right, some (129 : State)⟩, ⟨true, .right, some (137 : State)⟩)
              else
                if q.val < 140 then
                  (⟨false, .right, some (77 : State)⟩, ⟨true, .right, some (128 : State)⟩)
                else
                  (⟨false, .right, some (24 : State)⟩, ⟨true, .right, some (134 : State)⟩)
          else
            if q.val < 144 then
              if q.val < 142 then
                (⟨false, .right, some (140 : State)⟩, ⟨true, .right, some (21 : State)⟩)
              else
                if q.val < 143 then
                  (⟨false, .right, some (138 : State)⟩, ⟨true, .right, some (141 : State)⟩)
                else
                  (⟨false, .right, some (28 : State)⟩, ⟨true, .right, some (142 : State)⟩)
            else
              if q.val < 146 then
                if q.val < 145 then
                  (⟨false, .right, some (143 : State)⟩, ⟨true, .right, some (18 : State)⟩)
                else
                  (⟨false, .right, some (26 : State)⟩, ⟨true, .right, some (144 : State)⟩)
              else
                if q.val < 147 then
                  (⟨false, .right, some (145 : State)⟩, ⟨true, .right, some (35 : State)⟩)
                else
                  (⟨false, .right, some (115 : State)⟩, ⟨true, .right, some (146 : State)⟩)
    else
      if q.val < 173 then
        if q.val < 160 then
          if q.val < 154 then
            if q.val < 151 then
              if q.val < 149 then
                (⟨false, .right, some (24 : State)⟩, ⟨true, .right, some (147 : State)⟩)
              else
                if q.val < 150 then
                  (⟨false, .right, some (148 : State)⟩, ⟨true, .right, some (34 : State)⟩)
                else
                  (⟨false, .right, some (139 : State)⟩, ⟨true, .right, some (119 : State)⟩)
            else
              if q.val < 152 then
                (⟨false, .right, some (24 : State)⟩, ⟨true, .right, some (149 : State)⟩)
              else
                if q.val < 153 then
                  (⟨false, .right, some (151 : State)⟩, ⟨true, .right, some (122 : State)⟩)
                else
                  (⟨false, .right, some (162 : State)⟩, ⟨true, .right, some (152 : State)⟩)
          else
            if q.val < 157 then
              if q.val < 155 then
                (⟨false, .right, some (150 : State)⟩, ⟨true, .right, some (153 : State)⟩)
              else
                if q.val < 156 then
                  (⟨false, .right, some (154 : State)⟩, ⟨true, .right, some (16 : State)⟩)
                else
                  (⟨false, .right, some (25 : State)⟩, ⟨true, .right, some (155 : State)⟩)
            else
              if q.val < 158 then
                (⟨false, .right, some (81 : State)⟩, ⟨true, .right, some (5 : State)⟩)
              else
                if q.val < 159 then
                  (⟨false, .right, some (81 : State)⟩, ⟨true, .right, some (124 : State)⟩)
                else
                  (⟨false, .right, some (158 : State)⟩, ⟨true, .right, some (126 : State)⟩)
        else
          if q.val < 166 then
            if q.val < 163 then
              if q.val < 161 then
                (⟨false, .right, some (157 : State)⟩, ⟨true, .right, some (0 : State)⟩)
              else
                if q.val < 162 then
                  (⟨false, .right, some (159 : State)⟩, ⟨true, .right, some (160 : State)⟩)
                else
                  (⟨false, .right, some (157 : State)⟩, ⟨true, .right, some (161 : State)⟩)
            else
              if q.val < 164 then
                (⟨true, .left, some (164 : State)⟩, ⟨false, .left, some (170 : State)⟩)
              else
                if q.val < 165 then
                  (⟨true, .left, some (37 : State)⟩, ⟨false, .right, some (164 : State)⟩)
                else
                  (⟨true, .right, some (196 : State)⟩, ⟨true, .right, some (165 : State)⟩)
          else
            if q.val < 169 then
              if q.val < 167 then
                (⟨false, .left, some (163 : State)⟩, ⟨false, .right, some (166 : State)⟩)
              else
                if q.val < 168 then
                  (⟨false, .left, some (176 : State)⟩, ⟨false, .left, some (197 : State)⟩)
                else
                  (⟨false, .left, some (172 : State)⟩, ⟨true, .left, some (170 : State)⟩)
            else
              if q.val < 171 then
                if q.val < 170 then
                  (⟨false, .left, some (197 : State)⟩, ⟨true, .left, some (187 : State)⟩)
                else
                  (⟨false, .left, some (175 : State)⟩, ⟨true, .left, some (170 : State)⟩)
              else
                if q.val < 172 then
                  (⟨false, .right, some (178 : State)⟩, ⟨true, .right, some (171 : State)⟩)
                else
                  (⟨false, .left, some (194 : State)⟩, ⟨true, .left, some (170 : State)⟩)
      else
        if q.val < 185 then
          if q.val < 179 then
            if q.val < 176 then
              if q.val < 174 then
                (⟨false, .left, some (179 : State)⟩, ⟨false, .right, some (165 : State)⟩)
              else
                if q.val < 175 then
                  (⟨false, .right, some (180 : State)⟩, ⟨true, .right, some (174 : State)⟩)
                else
                  (⟨false, .left, some (185 : State)⟩, ⟨true, .left, some (170 : State)⟩)
            else
              if q.val < 177 then
                (⟨false, .left, some (181 : State)⟩, ⟨false, .left, none⟩)
              else
                if q.val < 178 then
                  (⟨false, .right, some (183 : State)⟩, ⟨true, .right, some (177 : State)⟩)
                else
                  (⟨false, .right, some (177 : State)⟩, ⟨true, .right, some (178 : State)⟩)
          else
            if q.val < 182 then
              if q.val < 180 then
                (⟨true, .right, some (179 : State)⟩, ⟨true, .left, some (170 : State)⟩)
              else
                if q.val < 181 then
                  (⟨false, .right, some (186 : State)⟩, ⟨true, .right, some (180 : State)⟩)
                else
                  (⟨true, .right, some (189 : State)⟩, ⟨false, .left, some (181 : State)⟩)
            else
              if q.val < 183 then
                (⟨false, .left, some (181 : State)⟩, ⟨true, .left, some (187 : State)⟩)
              else
                if q.val < 184 then
                  (⟨false, .right, some (174 : State)⟩, ⟨true, .right, some (183 : State)⟩)
                else
                  (⟨false, .left, some (179 : State)⟩, ⟨false, .right, some (191 : State)⟩)
        else
          if q.val < 191 then
            if q.val < 188 then
              if q.val < 186 then
                (⟨false, .left, some (195 : State)⟩, ⟨true, .left, some (170 : State)⟩)
              else
                if q.val < 187 then
                  (⟨false, .right, some (163 : State)⟩, ⟨true, .right, some (186 : State)⟩)
                else
                  (⟨false, .left, some (182 : State)⟩, ⟨true, .left, some (187 : State)⟩)
            else
              if q.val < 189 then
                (⟨false, .right, some (171 : State)⟩, ⟨true, .right, some (188 : State)⟩)
              else
                if q.val < 190 then
                  (⟨false, .right, some (189 : State)⟩, ⟨false, .right, some (166 : State)⟩)
                else
                  (⟨false, .right, some (188 : State)⟩, ⟨true, .right, some (190 : State)⟩)
          else
            if q.val < 194 then
              if q.val < 192 then
                (⟨false, .right, some (193 : State)⟩, ⟨true, .right, some (191 : State)⟩)
              else
                if q.val < 193 then
                  (⟨true, .left, some (187 : State)⟩, ⟨true, .right, some (169 : State)⟩)
                else
                  (⟨true, .right, some (165 : State)⟩, ⟨true, .right, some (191 : State)⟩)
            else
              if q.val < 196 then
                if q.val < 195 then
                  (⟨false, .right, some (194 : State)⟩, ⟨true, .right, some (13 : State)⟩)
                else
                  (⟨false, .left, some (168 : State)⟩, ⟨true, .left, some (170 : State)⟩)
              else
                if q.val < 197 then
                  (⟨false, .right, some (192 : State)⟩, ⟨false, .right, some (165 : State)⟩)
                else
                  (⟨true, .left, some (167 : State)⟩, ⟨true, .left, some (197 : State)⟩)
def machine (q : State) (read : Bool) : Instruction 198 :=
  if read then (instructionPair q).2 else (instructionPair q).1

def renderBit (b : Bool) : String := if b then "1" else "0"
def renderDirection : Direction → String | .left => "L" | .right => "R"
def renderTarget : Option State → String | none => "halt" | some q => name q

def renderRow (q : State) (read : Bool) : String :=
  let row := machine q read
  name q ++ " " ++ renderBit read ++ " " ++ renderBit row.write ++ " " ++
    renderDirection row.move ++ " " ++ renderTarget row.next ++ "\n"

def literalOrder : List State := [138, 171, 197, 179, 172, 39, 133, 187, 183, 5, 155, 101, 178, 119, 144, 72, 125, 78, 35, 0, 165, 52, 63, 175, 108, 18, 148, 29, 54, 46, 8, 98, 2, 120, 1, 82, 151, 3, 189, 118, 115, 93, 79, 190, 121, 31, 170, 23, 17, 154, 86, 74, 41, 134, 26, 36, 92, 94, 61, 161, 59, 169, 97, 11, 139, 64, 141, 89, 176, 57, 33, 24, 193, 40, 34, 168, 181, 7, 177, 106, 12, 182, 83, 95, 19, 69, 14, 185, 37, 27, 48, 157, 192, 163, 15, 13, 135, 164, 58, 77, 73, 107, 146, 145, 159, 45, 53, 88, 32, 129, 174, 102, 113, 47, 124, 99, 130, 167, 188, 62, 152, 49, 16, 160, 173, 136, 132, 60, 70, 127, 80, 38, 42, 71, 50, 65, 149, 21, 156, 91, 22, 186, 28, 191, 162, 180, 109, 105, 90, 110, 75, 43, 117, 56, 126, 81, 10, 123, 112, 140, 194, 51, 30, 184, 6, 68, 131, 84, 166, 114, 4, 9, 153, 66, 100, 142, 128, 195, 44, 87, 111, 150, 196, 158, 20, 104, 116, 143, 147, 55, 76, 137, 96, 67, 25, 103, 122, 85]

theorem literalOrder_size : literalOrder.length = 198 := by decide +kernel

def serializedRows : List String :=
  literalOrder.flatMap fun q => [renderRow q false, renderRow q true]

def literalRows : List String := [
"e:19 0 0 R e:10\n",
"e:19 1 1 R e:18\n",
"k:22 0 0 R k:33\n",
"k:22 1 1 R k:22\n",
"k:97 0 1 L k:113\n",
"k:97 1 1 L k:97\n",
"k:35 0 1 R k:35\n",
"k:35 1 1 L k:2\n",
"k:23 0 0 L k:75\n",
"k:23 1 1 L k:2\n",
"d:148 0 0 R a:CD:5\n",
"d:148 1 0 L k:2\n",
"e:14 0 0 R d:67\n",
"e:14 1 1 R e:13\n",
"k:54 0 0 L k:40\n",
"k:54 1 1 L k:54\n",
"k:48 0 0 R k:25\n",
"k:48 1 1 R k:48\n",
"a:CI:1 0 0 R k:49\n",
"a:CI:1 1 0 R k:25\n",
"e:34 0 0 R e:33\n",
"e:34 1 1 R d:101\n",
"d:64 0 0 R d:65\n",
"d:64 1 1 R d:26\n",
"k:33 0 0 R k:32\n",
"k:33 1 1 R k:33\n",
"d:82 0 0 R d:83\n",
"d:82 1 1 R d:84\n",
"e:24 0 0 R e:23\n",
"e:24 1 1 R d:104\n",
"d:3 0 0 R d:8\n",
"d:3 1 1 R d:5\n",
"d:98 0 0 L d:75\n",
"d:98 1 1 R d:87\n",
"d:40 0 0 L d:161\n",
"d:40 1 0 L k16share:0\n",
"d:144 0 0 L d:84\n",
"d:144 1 1 R d:142\n",
"a:CD:1 0 0 L d:71\n",
"a:CD:1 1 1 L d:130\n",
"k:0 0 1 R k:94\n",
"k:0 1 1 R k:0\n",
"d:160 0 0 R a:CD:6\n",
"d:160 1 1 R d:161\n",
"d:20 0 0 R a:CD:7\n",
"d:20 1 1 R d:21\n",
"k:3 0 0 L k:5\n",
"k:3 1 1 L k:2\n",
"d:70 0 0 R d:50\n",
"d:70 1 1 R d:71\n",
"d:104 0 0 R d:85\n",
"d:104 1 1 R d:99\n",
"e:28 0 0 R d:118\n",
"e:28 1 1 R e:27\n",
"d:13 0 0 R a:CI:8\n",
"d:13 1 1 R d:14\n",
"d:162 0 0 R a:CD:5\n",
"d:162 1 0 L k16share:0\n",
"d:154 0 0 R a:CD:5\n",
"d:154 1 1 R d:155\n",
"a:CI:4 0 0 L d:40\n",
"a:CI:4 1 0 R k:48\n",
"d:61 0 0 R a:CI:6\n",
"d:61 1 1 R d:62\n",
"a:CD:6 0 0 L d:166\n",
"a:CD:6 1 1 L d:61\n",
"d:83 0 0 L d:99\n",
"d:83 1 1 L d:77\n",
"a:CD:5 0 0 R k:24\n",
"a:CD:5 1 0 R k:55\n",
"d:45 0 0 R a:CD:1\n",
"d:45 1 1 R d:19\n",
"e:30 0 0 R d:118\n",
"e:30 1 1 R e:29\n",
"a:CD:7 0 0 R k:24\n",
"a:CD:7 1 0 R k:33\n",
"k:6 0 0 R k:6\n",
"k:6 1 0 R k:10\n",
"d:80 0 0 R d:44\n",
"d:80 1 1 R d:65\n",
"d:78 0 0 R d:43\n",
"d:78 1 1 R d:67\n",
"d:56 0 0 L d:25\n",
"d:56 1 1 R a:CI:7\n",
"d:42 0 0 R d:43\n",
"d:42 1 1 R d:63\n",
"k:60 0 0 R k:55\n",
"k:60 1 1 R k:60\n",
"d:84 0 0 R d:85\n",
"d:84 1 1 R d:118\n",
"d:134 0 0 R d:85\n",
"d:134 1 1 R d:109\n",
"k:2 0 0 L k:3\n",
"k:2 1 1 L k:2\n",
"d:116 0 0 R d:98\n",
"d:116 1 1 R d:87\n",
"d:102 0 0 R d:63\n",
"d:102 1 1 R d:98\n",
"e:33 0 0 R e:3\n",
"e:33 1 1 R e:32\n",
"d:5 0 0 R a:CI:0\n",
"d:5 1 1 R d:6\n",
"d:31 0 0 R d:32\n",
"d:31 1 1 R d:157\n",
"d:15 0 0 R a:CI:7\n",
"d:15 1 1 R d:16\n",
"e:15 0 0 R e:7\n",
"e:15 1 1 R d:116\n",
"d:126 0 0 R d:108\n",
"d:126 1 1 R d:127\n",
"d:145 0 0 R d:87\n",
"d:145 1 1 R d:74\n",
"d:55 0 0 R a:CI:7\n",
"d:55 1 1 R d:56\n",
"d:57 0 0 R a:CD:7\n",
"d:57 1 1 R d:69\n",
"d:19 0 0 R a:CI:6\n",
"d:19 1 0 L k16share:0\n",
"e:8 0 0 R e:6\n",
"e:8 1 1 R e:7\n",
"d:17 0 0 R a:CD:6\n",
"d:17 1 0 L k:302\n",
"k:198 0 0 L k:97\n",
"k:198 1 1 L k:54\n",
"d:60 0 0 R a:CI:3\n",
"d:60 1 1 R d:61\n",
"a:CI:7 0 0 L d:61\n",
"a:CI:7 1 1 L d:20\n",
"e:2 0 0 R d:39\n",
"e:2 1 1 R e:1\n",
"d:21 0 0 R a:CI:8\n",
"d:21 1 0 L k16share:0\n",
"e:21 0 0 R e:20\n",
"e:21 1 1 R d:109\n",
"d:52 0 0 R a:CI:7\n",
"d:52 1 1 R a:CD:6\n",
"k:302 0 0 L k:4\n",
"k:302 1 0 L halt\n",
"d:165 0 0 R d:166\n",
"d:165 1 1 R d:64\n",
"d:142 0 0 R d:85\n",
"d:142 1 1 R d:130\n",
"d:118 0 0 L d:127\n",
"d:118 1 1 R d:87\n",
"k:74 0 1 R k:0\n",
"k:74 1 1 R k:64\n",
"d:149 0 0 R d:150\n",
"d:149 1 1 R d:151\n",
"d:143 0 0 R d:144\n",
"d:143 1 1 R d:145\n",
"k:15 0 0 L k:23\n",
"k:15 1 1 L k:2\n",
"k:4 0 1 R k:6\n",
"k:4 1 0 L k:4\n",
"a:CI:3 0 0 L d:40\n",
"a:CI:3 1 0 R k:32\n",
"k:32 0 0 R k:48\n",
"k:32 1 1 R k:32\n",
"d:69 0 0 R a:CI:2\n",
"d:69 1 1 L d:56\n",
"a:CI:8 0 0 L d:40\n",
"a:CI:8 1 0 R k:36\n",
"k:40 0 0 L k:4\n",
"k:40 1 1 L k:54\n",
"d:46 0 0 R d:47\n",
"d:46 1 1 R d:49\n",
"d:59 0 0 R d:60\n",
"d:59 1 1 R d:23\n",
"d:105 0 0 R d:79\n",
"d:105 1 1 R d:118\n",
"d:26 0 0 R a:CD:6\n",
"d:26 1 1 R d:147\n",
"d:1 0 0 R d:2\n",
"d:1 1 1 R d:22\n",
"k:5 0 0 L k:9\n",
"k:5 1 1 L k:2\n",
"d:146 0 0 R d:147\n",
"d:146 1 1 R d:148\n",
"d:127 0 0 R d:43\n",
"d:127 1 1 R d:105\n",
"d:157 0 0 R d:74\n",
"d:157 1 1 R d:158\n",
"e:4 0 0 R d:44\n",
"e:4 1 1 R a:CI:1\n",
"k:66 0 1 L k:54\n",
"k:66 1 1 R k:198\n",
"k16share:0 0 1 L k16share:1\n",
"k16share:0 1 0 L k:2\n",
"d:10 0 0 R a:CD:6\n",
"d:10 1 1 R d:11\n",
"d:0 0 0 R d:1\n",
"d:0 1 1 R d:28\n",
"e:16 0 0 R e:14\n",
"e:16 1 1 R e:15\n",
"k16share:1 0 1 L d:146\n",
"k16share:1 1 0 R k16share:1\n",
"d:166 0 0 R a:CD:5\n",
"d:166 1 1 L d:16\n",
"d:39 0 0 R a:CD:6\n",
"d:39 1 1 R d:40\n",
"d:30 0 0 R d:31\n",
"d:30 1 0 L d:162\n",
"d:7 0 0 R a:CI:0\n",
"d:7 1 1 R d:8\n",
"e:26 0 0 R e:25\n",
"e:26 1 1 R d:144\n",
"e:25 0 0 R d:126\n",
"e:25 1 1 R e:24\n",
"e:6 0 0 R e:5\n",
"e:6 1 1 R d:99\n",
"d:153 0 0 R a:CD:5\n",
"d:153 1 1 R d:154\n",
"d:161 0 0 R d:162\n",
"d:161 1 1 R d:163\n",
"d:51 0 0 R a:CD:1\n",
"d:51 1 1 R d:52\n",
"d:14 0 0 R d:15\n",
"d:14 1 0 L k16share:0\n",
"e:10 0 0 R d:130\n",
"e:10 1 1 R d:105\n",
"k:25 0 0 R k:36\n",
"k:25 1 1 R k:25\n",
"d:65 0 0 L d:146\n",
"d:65 1 1 R d:61\n",
"d:76 0 0 R d:63\n",
"d:76 1 1 R d:77\n",
"d:155 0 0 R a:CD:5\n",
"d:155 1 1 R a:CD:5\n",
"d:97 0 0 R d:98\n",
"d:97 1 1 R d:118\n",
"d:62 0 0 R a:CI:1\n",
"d:62 1 0 L d:162\n",
"e:11 0 0 R d:108\n",
"e:11 1 1 R d:134\n",
"k:113 0 0 L k:302\n",
"k:113 1 0 L k:97\n",
"k:55 0 0 R k:22\n",
"k:55 1 1 R k:55\n",
"d:2 0 0 R d:3\n",
"d:2 1 1 R d:12\n",
"e:31 0 0 R e:30\n",
"e:31 1 1 R d:85\n",
"d:158 0 0 R d:159\n",
"d:158 1 1 R d:164\n",
"d:101 0 0 R d:102\n",
"d:101 1 1 R d:104\n",
"e:7 0 0 R e:4\n",
"e:7 1 1 R a:CD:1\n",
"k:24 0 0 L k:35\n",
"k:24 1 0 R k:0\n",
"e:17 0 0 R e:7\n",
"e:17 1 1 R e:16\n",
"e:13 0 0 R e:7\n",
"e:13 1 1 R e:8\n",
"d:18 0 0 R a:CD:7\n",
"d:18 1 1 R d:19\n",
"d:28 0 0 R d:29\n",
"d:28 1 1 R d:149\n",
"e:0 0 0 R d:66\n",
"e:0 1 1 R d:73\n",
"d:43 0 0 R d:44\n",
"d:43 1 1 R d:59\n",
"d:147 0 0 R a:CI:4\n",
"d:147 1 0 L k16share:1\n",
"d:150 0 0 R a:CI:4\n",
"d:150 1 1 R d:79\n",
"d:29 0 0 R a:CI:3\n",
"d:29 1 1 R d:30\n",
"d:159 0 0 R d:45\n",
"d:159 1 1 R d:160\n",
"d:22 0 0 R d:23\n",
"d:22 1 1 R d:25\n",
"e:29 0 0 R e:28\n",
"e:29 1 1 R d:143\n",
"d:109 0 0 R d:102\n",
"d:109 1 1 R d:85\n",
"e:35 0 0 R d:12\n",
"e:35 1 1 R e:34\n",
"d:54 0 0 R d:55\n",
"d:54 1 0 L d:162\n",
"d:11 0 0 R a:CI:0\n",
"d:11 1 0 L k16share:0\n",
"k:51 0 0 R k16share:0\n",
"k:51 1 1 R k:51\n",
"d:129 0 0 R d:130\n",
"d:129 1 1 R d:74\n",
"k:64 0 0 R k:74\n",
"k:64 1 1 R k:64\n",
"e:9 0 0 R e:4\n",
"e:9 1 1 R e:8\n",
"k:36 0 0 R k:51\n",
"k:36 1 1 R k:36\n",
"d:71 0 0 R a:CD:7\n",
"d:71 1 1 R a:CI:5\n",
"d:68 0 0 R d:69\n",
"d:68 1 1 R d:57\n",
"d:53 0 0 R a:CD:6\n",
"d:53 1 1 R d:54\n",
"d:73 0 0 R d:74\n",
"d:73 1 1 R d:75\n",
"d:32 0 0 R a:CI:3\n",
"d:32 1 1 R d:33\n",
"d:151 0 0 R d:152\n",
"d:151 1 1 R d:83\n",
"d:8 0 0 R a:CI:8\n",
"d:8 1 1 R a:CD:6\n",
"d:164 0 0 R d:165\n",
"d:164 1 1 R d:146\n",
"d:99 0 0 R d:87\n",
"d:99 1 1 R d:67\n",
"d:44 0 0 R d:45\n",
"d:44 1 1 R d:46\n",
"a:CI:6 0 0 R k:49\n",
"a:CI:6 1 0 R k:60\n",
"d:87 0 0 R d:67\n",
"d:87 1 1 R a:CI:1\n",
"d:75 0 0 R d:76\n",
"d:75 1 1 R d:78\n",
"e:20 0 0 R d:118\n",
"e:20 1 1 R e:15\n",
"k:75 0 0 R k:75\n",
"k:75 1 1 R d:0\n",
"d:16 0 0 R d:17\n",
"d:16 1 1 R d:18\n",
"d:130 0 0 R a:CI:1\n",
"d:130 1 1 R d:87\n",
"k:49 0 0 L k:35\n",
"k:49 1 0 R k:64\n",
"a:CI:2 0 0 L d:40\n",
"a:CI:2 1 0 R k:51\n",
"d:25 0 0 R d:12\n",
"d:25 1 1 R d:26\n",
"e:12 0 0 R e:11\n",
"e:12 1 1 R d:82\n",
"d:47 0 0 R a:CI:2\n",
"d:47 1 1 R a:CI:7\n",
"k:10 0 0 L k16share:0\n",
"k:10 1 0 R k:10\n",
"d:77 0 0 R d:78\n",
"d:77 1 1 R d:79\n",
"a:CI:0 0 0 L d:40\n",
"a:CI:0 1 0 R k:22\n",
"a:CI:5 0 0 L d:61\n",
"a:CI:5 1 1 L d:65\n",
"e:32 0 0 R e:9\n",
"e:32 1 1 R e:31\n",
"d:23 0 0 R a:CD:6\n",
"d:23 1 1 R d:24\n",
"d:63 0 0 R d:44\n",
"d:63 1 1 R d:64\n",
"e:22 0 0 R e:19\n",
"e:22 1 1 R e:21\n",
"e:1 0 0 R d:42\n",
"e:1 1 1 R e:0\n",
"k:9 0 0 L k:15\n",
"k:9 1 1 L k:2\n",
"d:152 0 0 R d:153\n",
"d:152 1 1 R d:148\n",
"d:50 0 0 R d:51\n",
"d:50 1 1 R d:53\n",
"d:74 0 0 L d:101\n",
"d:74 1 1 R d:67\n",
"e:3 0 0 R e:2\n",
"e:3 1 1 R d:82\n",
"k:94 0 0 R k:66\n",
"k:94 1 0 R k:0\n",
"e:5 0 0 R d:44\n",
"e:5 1 1 R d:97\n",
"d:108 0 0 R a:CI:1\n",
"d:108 1 1 R d:97\n",
"d:67 0 0 R d:68\n",
"d:67 1 1 R d:70\n",
"d:79 0 0 R d:80\n",
"d:79 1 1 R d:39\n",
"e:23 0 0 R d:129\n",
"e:23 1 1 R e:22\n",
"e:27 0 0 R d:78\n",
"e:27 1 1 R e:26\n",
"d:163 0 0 R a:CI:5\n",
"d:163 1 1 R d:39\n",
"d:33 0 0 R e:35\n",
"d:33 1 0 L k16share:0\n",
"e:18 0 0 R e:12\n",
"e:18 1 1 R e:17\n",
"d:6 0 0 R d:7\n",
"d:6 1 1 R d:10\n",
"d:24 0 0 R a:CI:3\n",
"d:24 1 0 L k16share:0\n",
"d:12 0 0 R d:13\n",
"d:12 1 1 R d:20\n",
"d:66 0 0 R d:25\n",
"d:66 1 1 R d:67\n",
"d:85 0 0 L d:75\n",
"d:85 1 1 R d:118\n",
"d:49 0 0 R d:50\n",
"d:49 1 1 R d:57\n"]

theorem serialized_exact : serializedRows = literalRows := by decide +kernel
#print axioms serialized_exact
end CS198.Table
