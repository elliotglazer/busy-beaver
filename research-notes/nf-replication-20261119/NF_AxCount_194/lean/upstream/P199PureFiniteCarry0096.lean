module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified96 : checkRange 96 2 = true := rfl
private theorem half96 : P199PureRanges.Between (fun i => check i = true) 96 98 := fun _ hl hu => checked_in_range verified96 hl hu
private theorem verified98 : checkRange 98 2 = true := rfl
private theorem half98 : P199PureRanges.Between (fun i => check i = true) 98 100 := fun _ hl hu => checked_in_range verified98 hl hu
private theorem verified100 : checkRange 100 2 = true := rfl
private theorem half100 : P199PureRanges.Between (fun i => check i = true) 100 102 := fun _ hl hu => checked_in_range verified100 hl hu
private theorem verified102 : checkRange 102 2 = true := rfl
private theorem half102 : P199PureRanges.Between (fun i => check i = true) 102 104 := fun _ hl hu => checked_in_range verified102 hl hu
private theorem verified104 : checkRange 104 2 = true := rfl
private theorem half104 : P199PureRanges.Between (fun i => check i = true) 104 106 := fun _ hl hu => checked_in_range verified104 hl hu
private theorem verified106 : checkRange 106 2 = true := rfl
private theorem half106 : P199PureRanges.Between (fun i => check i = true) 106 108 := fun _ hl hu => checked_in_range verified106 hl hu
private theorem verified108 : checkRange 108 2 = true := rfl
private theorem half108 : P199PureRanges.Between (fun i => check i = true) 108 110 := fun _ hl hu => checked_in_range verified108 hl hu
private theorem verified110 : checkRange 110 2 = true := rfl
private theorem half110 : P199PureRanges.Between (fun i => check i = true) 110 112 := fun _ hl hu => checked_in_range verified110 hl hu
private theorem verified112 : checkRange 112 2 = true := rfl
private theorem half112 : P199PureRanges.Between (fun i => check i = true) 112 114 := fun _ hl hu => checked_in_range verified112 hl hu
private theorem verified114 : checkRange 114 2 = true := rfl
private theorem half114 : P199PureRanges.Between (fun i => check i = true) 114 116 := fun _ hl hu => checked_in_range verified114 hl hu
private theorem verified116 : checkRange 116 2 = true := rfl
private theorem half116 : P199PureRanges.Between (fun i => check i = true) 116 118 := fun _ hl hu => checked_in_range verified116 hl hu
private theorem verified118 : checkRange 118 2 = true := rfl
private theorem half118 : P199PureRanges.Between (fun i => check i = true) 118 120 := fun _ hl hu => checked_in_range verified118 hl hu
private theorem verified120 : checkRange 120 2 = true := rfl
private theorem half120 : P199PureRanges.Between (fun i => check i = true) 120 122 := fun _ hl hu => checked_in_range verified120 hl hu
private theorem verified122 : checkRange 122 2 = true := rfl
private theorem half122 : P199PureRanges.Between (fun i => check i = true) 122 124 := fun _ hl hu => checked_in_range verified122 hl hu
private theorem verified124 : checkRange 124 2 = true := rfl
private theorem half124 : P199PureRanges.Between (fun i => check i = true) 124 126 := fun _ hl hu => checked_in_range verified124 hl hu
private theorem verified126 : checkRange 126 2 = true := rfl
private theorem half126 : P199PureRanges.Between (fun i => check i = true) 126 128 := fun _ hl hu => checked_in_range verified126 hl hu
private theorem verified128 : checkRange 128 2 = true := rfl
private theorem half128 : P199PureRanges.Between (fun i => check i = true) 128 130 := fun _ hl hu => checked_in_range verified128 hl hu
private theorem verified130 : checkRange 130 2 = true := rfl
private theorem half130 : P199PureRanges.Between (fun i => check i = true) 130 132 := fun _ hl hu => checked_in_range verified130 hl hu
private theorem verified132 : checkRange 132 2 = true := rfl
private theorem half132 : P199PureRanges.Between (fun i => check i = true) 132 134 := fun _ hl hu => checked_in_range verified132 hl hu
private theorem verified134 : checkRange 134 2 = true := rfl
private theorem half134 : P199PureRanges.Between (fun i => check i = true) 134 136 := fun _ hl hu => checked_in_range verified134 hl hu
private theorem verified136 : checkRange 136 2 = true := rfl
private theorem half136 : P199PureRanges.Between (fun i => check i = true) 136 138 := fun _ hl hu => checked_in_range verified136 hl hu
private theorem verified138 : checkRange 138 2 = true := rfl
private theorem half138 : P199PureRanges.Between (fun i => check i = true) 138 140 := fun _ hl hu => checked_in_range verified138 hl hu
private theorem verified140 : checkRange 140 2 = true := rfl
private theorem half140 : P199PureRanges.Between (fun i => check i = true) 140 142 := fun _ hl hu => checked_in_range verified140 hl hu
private theorem verified142 : checkRange 142 2 = true := rfl
private theorem half142 : P199PureRanges.Between (fun i => check i = true) 142 144 := fun _ hl hu => checked_in_range verified142 hl hu
theorem block96 : P199PureRanges.Between (fun i => check i = true) 96 144 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half96 (P199PureRanges.join half98 half100)) (P199PureRanges.join half102 (P199PureRanges.join half104 half106))) (P199PureRanges.join (P199PureRanges.join half108 (P199PureRanges.join half110 half112)) (P199PureRanges.join half114 (P199PureRanges.join half116 half118)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half120 (P199PureRanges.join half122 half124)) (P199PureRanges.join half126 (P199PureRanges.join half128 half130))) (P199PureRanges.join (P199PureRanges.join half132 (P199PureRanges.join half134 half136)) (P199PureRanges.join half138 (P199PureRanges.join half140 half142)))))
end P199.FiniteCarry.Pure
