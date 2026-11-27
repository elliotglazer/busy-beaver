module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified5040 : checkRange 5040 2 = true := rfl
private theorem half5040 : P199PureRanges.Between (fun i => check i = true) 5040 5042 := fun _ hl hu => checked_in_range verified5040 hl hu
private theorem verified5042 : checkRange 5042 2 = true := rfl
private theorem half5042 : P199PureRanges.Between (fun i => check i = true) 5042 5044 := fun _ hl hu => checked_in_range verified5042 hl hu
private theorem verified5044 : checkRange 5044 2 = true := rfl
private theorem half5044 : P199PureRanges.Between (fun i => check i = true) 5044 5046 := fun _ hl hu => checked_in_range verified5044 hl hu
private theorem verified5046 : checkRange 5046 2 = true := rfl
private theorem half5046 : P199PureRanges.Between (fun i => check i = true) 5046 5048 := fun _ hl hu => checked_in_range verified5046 hl hu
private theorem verified5048 : checkRange 5048 2 = true := rfl
private theorem half5048 : P199PureRanges.Between (fun i => check i = true) 5048 5050 := fun _ hl hu => checked_in_range verified5048 hl hu
private theorem verified5050 : checkRange 5050 2 = true := rfl
private theorem half5050 : P199PureRanges.Between (fun i => check i = true) 5050 5052 := fun _ hl hu => checked_in_range verified5050 hl hu
private theorem verified5052 : checkRange 5052 2 = true := rfl
private theorem half5052 : P199PureRanges.Between (fun i => check i = true) 5052 5054 := fun _ hl hu => checked_in_range verified5052 hl hu
private theorem verified5054 : checkRange 5054 2 = true := rfl
private theorem half5054 : P199PureRanges.Between (fun i => check i = true) 5054 5056 := fun _ hl hu => checked_in_range verified5054 hl hu
private theorem verified5056 : checkRange 5056 2 = true := rfl
private theorem half5056 : P199PureRanges.Between (fun i => check i = true) 5056 5058 := fun _ hl hu => checked_in_range verified5056 hl hu
private theorem verified5058 : checkRange 5058 2 = true := rfl
private theorem half5058 : P199PureRanges.Between (fun i => check i = true) 5058 5060 := fun _ hl hu => checked_in_range verified5058 hl hu
private theorem verified5060 : checkRange 5060 2 = true := rfl
private theorem half5060 : P199PureRanges.Between (fun i => check i = true) 5060 5062 := fun _ hl hu => checked_in_range verified5060 hl hu
private theorem verified5062 : checkRange 5062 2 = true := rfl
private theorem half5062 : P199PureRanges.Between (fun i => check i = true) 5062 5064 := fun _ hl hu => checked_in_range verified5062 hl hu
private theorem verified5064 : checkRange 5064 2 = true := rfl
private theorem half5064 : P199PureRanges.Between (fun i => check i = true) 5064 5066 := fun _ hl hu => checked_in_range verified5064 hl hu
private theorem verified5066 : checkRange 5066 2 = true := rfl
private theorem half5066 : P199PureRanges.Between (fun i => check i = true) 5066 5068 := fun _ hl hu => checked_in_range verified5066 hl hu
private theorem verified5068 : checkRange 5068 2 = true := rfl
private theorem half5068 : P199PureRanges.Between (fun i => check i = true) 5068 5070 := fun _ hl hu => checked_in_range verified5068 hl hu
private theorem verified5070 : checkRange 5070 2 = true := rfl
private theorem half5070 : P199PureRanges.Between (fun i => check i = true) 5070 5072 := fun _ hl hu => checked_in_range verified5070 hl hu
private theorem verified5072 : checkRange 5072 2 = true := rfl
private theorem half5072 : P199PureRanges.Between (fun i => check i = true) 5072 5074 := fun _ hl hu => checked_in_range verified5072 hl hu
private theorem verified5074 : checkRange 5074 2 = true := rfl
private theorem half5074 : P199PureRanges.Between (fun i => check i = true) 5074 5076 := fun _ hl hu => checked_in_range verified5074 hl hu
private theorem verified5076 : checkRange 5076 2 = true := rfl
private theorem half5076 : P199PureRanges.Between (fun i => check i = true) 5076 5078 := fun _ hl hu => checked_in_range verified5076 hl hu
private theorem verified5078 : checkRange 5078 2 = true := rfl
private theorem half5078 : P199PureRanges.Between (fun i => check i = true) 5078 5080 := fun _ hl hu => checked_in_range verified5078 hl hu
private theorem verified5080 : checkRange 5080 2 = true := rfl
private theorem half5080 : P199PureRanges.Between (fun i => check i = true) 5080 5082 := fun _ hl hu => checked_in_range verified5080 hl hu
private theorem verified5082 : checkRange 5082 2 = true := rfl
private theorem half5082 : P199PureRanges.Between (fun i => check i = true) 5082 5084 := fun _ hl hu => checked_in_range verified5082 hl hu
private theorem verified5084 : checkRange 5084 2 = true := rfl
private theorem half5084 : P199PureRanges.Between (fun i => check i = true) 5084 5086 := fun _ hl hu => checked_in_range verified5084 hl hu
private theorem verified5086 : checkRange 5086 2 = true := rfl
private theorem half5086 : P199PureRanges.Between (fun i => check i = true) 5086 5088 := fun _ hl hu => checked_in_range verified5086 hl hu
theorem block5040 : P199PureRanges.Between (fun i => check i = true) 5040 5088 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half5040 (P199PureRanges.join half5042 half5044)) (P199PureRanges.join half5046 (P199PureRanges.join half5048 half5050))) (P199PureRanges.join (P199PureRanges.join half5052 (P199PureRanges.join half5054 half5056)) (P199PureRanges.join half5058 (P199PureRanges.join half5060 half5062)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half5064 (P199PureRanges.join half5066 half5068)) (P199PureRanges.join half5070 (P199PureRanges.join half5072 half5074))) (P199PureRanges.join (P199PureRanges.join half5076 (P199PureRanges.join half5078 half5080)) (P199PureRanges.join half5082 (P199PureRanges.join half5084 half5086)))))
end P199.FiniteCarry.Pure
